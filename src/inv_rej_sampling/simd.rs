//! Inverse rejection sampling on 128-bit vectors using `std::simd`.
//!
//! The words are sorted with a bitonic network so that all words below the
//! field modulus come first. Before sorting, such words are marked with the top
//! bit of the 16-bit lane, and the network moves marked words to the front.
//! Every stage can record which pairs were swapped, so the permutation can be
//! undone later without repeating the comparisons.
//!
//! Memory accesses depend only on the length of the array, never on its
//! contents. All words handled here must be below 4096.
//!
//! Requires a nightly toolchain with `#![feature(portable_simd)]` enabled at
//! the crate root.

use std::simd::{Simd, SimdElement, cmp::SimdPartialOrd, i16x8, num::SimdInt, simd_swizzle, u16x8};

use ctutils::{Choice, CtEq, CtOption, CtSelect};

/// Mask selecting the low 12 bits of a word.
const MASK_12BIT: u16 = 0x0FFF;

/// ML-KEM prime field modulus.
const Q: u16 = 3329;

/// Smallest array the stages can handle, one pair of vectors.
const MIN_LEN: usize = 16;

/// Loads eight consecutive words starting at `at`.
#[inline(always)]
fn load(arr: &[u16], at: usize) -> u16x8 {
    u16x8::from_slice(&arr[at..at + 8])
}

/// Stores eight words starting at `at`.
#[inline(always)]
fn store(arr: &mut [u16], at: usize, v: u16x8) {
    v.copy_to_slice(&mut arr[at..at + 8]);
}

/// Returns an all-ones lane for every word whose top bit is set.
#[inline(always)]
fn marked_mask(v: u16x8) -> i16x8 {
    v.simd_ge(u16x8::splat(0x8000)).to_simd()
}

/// Collects the lanes of an all-ones/all-zeros mask into the low bits of an integer.
#[inline(always)]
fn bitmask(m: i16x8) -> u64 {
    m.simd_lt(i16x8::splat(0)).to_bitmask()
}

/// Bitwise select: lanes of `a` where `m` is all-ones, lanes of `b` elsewhere.
#[inline(always)]
fn bitselect(m: i16x8, a: u16x8, b: u16x8) -> u16x8 {
    let m = m.cast::<u16>();
    (a & m) | (!m & b)
}

/// Mask of the pairs to exchange.
///
/// With `dir` set a pair is swapped when only the right key is marked,
/// otherwise when only the left key is marked.
#[inline(always)]
fn swap_mask(key_left: i16x8, key_right: i16x8, dir: bool) -> i16x8 {
    if dir {
        key_right & !key_left
    } else {
        key_left & !key_right
    }
}

/// Exchanges every lane of the vector with its comparator partner at distance `j`.
///
/// Only distances 1, 2 and 4 are valid, anything else is treated as 4.
#[inline(always)]
fn partner<T: SimdElement>(v: Simd<T, 8>, j: usize) -> Simd<T, 8> {
    match j {
        1 => simd_swizzle!(v, [1, 0, 3, 2, 5, 4, 7, 6]),
        2 => simd_swizzle!(v, [2, 3, 0, 1, 6, 7, 4, 5]),
        _ => simd_swizzle!(v, [4, 5, 6, 7, 0, 1, 2, 3]),
    }
}

/// Compare-exchange of eight word pairs located at `left` and `left + j`, with `j >= 8`.
///
/// Returns the mask of the pairs that were swapped.
#[inline(always)]
fn cmpexch_vec8(arr: &mut [u16], left: usize, j: usize, dir: bool) -> i16x8 {
    let v = load(arr, left);
    let w = load(arr, left + j);

    let swap = swap_mask(marked_mask(v), marked_mask(w), dir);

    store(arr, left, bitselect(swap, w, v));
    store(arr, left + j, bitselect(swap, v, w));
    swap
}

/// Compare-exchange of word pairs that live inside a single vector, at distance `j` in `{1, 2, 4}`.
///
/// `left` is the index of the first word of `v` in the array. Returns the
/// updated vector and a four-bit mask describing which pairs were swapped.
#[inline(always)]
fn cmpexch_inreg_vec8(v: u16x8, left: usize, k: usize, j: usize) -> (u16x8, u8) {
    let w = partner(v, j);

    let key_v = marked_mask(v);
    let key_w = marked_mask(w);

    let swap_if_dir = key_w & !key_v;
    let swap_if_not_dir = key_v & !key_w;

    let mut left_swap = if k >= 8 {
        if (left & k) == 0 {
            swap_if_dir
        } else {
            swap_if_not_dir
        }
    } else {
        let dir_mask = if k == 4 {
            i16x8::from_array([-1, -1, -1, -1, 0, 0, 0, 0])
        } else {
            i16x8::from_array([-1, -1, 0, 0, -1, -1, 0, 0])
        };
        (dir_mask & swap_if_dir) | (!dir_mask & swap_if_not_dir)
    };

    let left_mask = match j {
        1 => i16x8::from_array([-1, 0, -1, 0, -1, 0, -1, 0]),
        2 => i16x8::from_array([-1, -1, 0, 0, -1, -1, 0, 0]),
        _ => i16x8::from_array([-1, -1, -1, -1, 0, 0, 0, 0]),
    };
    left_swap &= left_mask;

    let m = bitmask(left_swap);
    let mask4 = match j {
        1 => ((m & 0x01) | ((m & 0x04) >> 1) | ((m & 0x10) >> 2) | ((m & 0x40) >> 3)) as u8,
        2 => ((m & 0x03) | ((m & 0x30) >> 2)) as u8,
        4 => (m & 0x0F) as u8,
        _ => unreachable!("in-register distance must be 1, 2 or 4"),
    };

    let right_swap = partner(left_swap, j);
    let full_swap = left_swap | right_swap;

    (bitselect(full_swap, w, v), mask4)
}

/// Undoes one compare-exchange of eight word pairs at `left` and `left + j`, using a recorded swap byte.
#[inline(always)]
fn undo_vec8(arr: &mut [u16], left: usize, j: usize, swaps: u8) {
    let lo = load(arr, left);
    let hi = load(arr, left + j);

    let bits = i16x8::from_array([1, 2, 4, 8, 16, 32, 64, 128]);
    let swap = (i16x8::splat(swaps as i16) & bits)
        .simd_gt(i16x8::splat(0))
        .to_simd();

    store(arr, left, bitselect(swap, hi, lo));
    store(arr, left + j, bitselect(swap, lo, hi));
}

/// Undoes one in-register compare-exchange using the four-bit mask recorded for this vector.
#[inline(always)]
fn undo_inreg_vec8(arr: &mut [u16], left: usize, j: usize, mask4: u8) {
    let v = load(arr, left);

    let bits = match j {
        1 => i16x8::from_array([1, 0, 2, 0, 4, 0, 8, 0]),
        2 => i16x8::from_array([1, 2, 0, 0, 4, 8, 0, 0]),
        _ => i16x8::from_array([1, 2, 4, 8, 0, 0, 0, 0]),
    };
    let left_swap = (i16x8::splat(mask4 as i16) & bits)
        .simd_gt(i16x8::splat(0))
        .to_simd();

    let w = partner(v, j);
    let right_swap = partner(left_swap, j);

    store(arr, left, bitselect(left_swap | right_swap, w, v));
}

/// Runs one bitonic stage with comparator distance `j >= 8` and records one swap byte per vector pair.
pub(crate) fn stage_vec128_bitonic(
    arr: &mut [u16],
    k: usize,
    j: usize,
    transcript: &mut [u8],
    t_idx: &mut usize,
) {
    for i in (0..arr.len()).step_by(2 * j) {
        let dir = (i & k) == 0;
        for step in (0..j).step_by(8) {
            let swap = cmpexch_vec8(arr, i + step, j, dir);
            transcript[*t_idx] = bitmask(swap) as u8;
            *t_idx += 1;
        }
    }
}

/// Same as [`stage_vec128_bitonic`] but discards the swap record.
pub(crate) fn stage_vec128_bitonic_no_transcript(arr: &mut [u16], k: usize, j: usize) {
    for i in (0..arr.len()).step_by(2 * j) {
        let dir = (i & k) == 0;
        for step in (0..j).step_by(8) {
            cmpexch_vec8(arr, i + step, j, dir);
        }
    }
}

/// Runs one bitonic stage with comparator distance `j` in `{1, 2, 4}` and records one byte per 16 words.
pub(crate) fn stage_vec128_inreg_bitonic(
    arr: &mut [u16],
    k: usize,
    j: usize,
    transcript: &mut [u8],
    t_idx: &mut usize,
) {
    for i in (0..arr.len()).step_by(16) {
        let (new_v0, mask_lo) = cmpexch_inreg_vec8(load(arr, i), i, k, j);
        let (new_v1, mask_hi) = cmpexch_inreg_vec8(load(arr, i + 8), i + 8, k, j);

        store(arr, i, new_v0);
        store(arr, i + 8, new_v1);

        transcript[*t_idx] = mask_lo | (mask_hi << 4);
        *t_idx += 1;
    }
}

/// Same as [`stage_vec128_inreg_bitonic`] but discards the swap record.
pub(crate) fn stage_vec128_inreg_bitonic_no_transcript(arr: &mut [u16], k: usize, j: usize) {
    for i in (0..arr.len()).step_by(16) {
        let (new_v0, _) = cmpexch_inreg_vec8(load(arr, i), i, k, j);
        let (new_v1, _) = cmpexch_inreg_vec8(load(arr, i + 8), i + 8, k, j);

        store(arr, i, new_v0);
        store(arr, i + 8, new_v1);
    }
}

/// Reverts a stage produced by [`stage_vec128_inreg_bitonic`], reading the transcript from `base`.
pub(crate) fn stage_vec128_inreg_bitonic_undo(
    arr: &mut [u16],
    j: usize,
    transcript: &[u8],
    base: usize,
) {
    let mut t_idx = base;
    for i in (0..arr.len()).step_by(16) {
        let byte = transcript[t_idx];
        undo_inreg_vec8(arr, i, j, byte & 0x0F);
        undo_inreg_vec8(arr, i + 8, j, byte >> 4);
        t_idx += 1;
    }
}

/// Reverts a stage produced by [`stage_vec128_bitonic`], reading the transcript from `base`.
pub(crate) fn stage_vec128_bitonic_undo(arr: &mut [u16], j: usize, transcript: &[u8], base: usize) {
    let mut t_idx = base;
    for i in (0..arr.len()).step_by(2 * j) {
        for step in (0..j).step_by(8) {
            undo_vec8(arr, i + step, j, transcript[t_idx]);
            t_idx += 1;
        }
    }
}

/// Number of stages in a bitonic network of size `n`.
const fn stage_count(n: usize) -> usize {
    let log = n.ilog2() as usize;
    log * (log + 1) / 2
}

/// Number of transcript bytes produced by sorting `n` words, one byte per 16 words in every stage.
pub const fn transcript_len(n: usize) -> usize {
    (n / 16) * stage_count(n)
}

/// Generates the `(k, j)` parameters of every stage of a bitonic network of size `n`.
fn stages(n: usize) -> impl DoubleEndedIterator<Item = (usize, usize)> {
    (1..=n.ilog2()).flat_map(|stage| {
        let k = 1usize << stage;
        (0..stage).map(move |step| (k, 1usize << (stage - 1 - step)))
    })
}

/// Sets the top bit of every word below the field modulus.
fn mark_valid(arr: &mut [u16]) {
    for chunk in arr.chunks_exact_mut(8) {
        let v = u16x8::from_slice(chunk);
        let valid = v.simd_lt(u16x8::splat(Q)).to_simd().cast::<u16>();
        (v | (valid & u16x8::splat(0x8000))).copy_to_slice(chunk);
    }
}

/// Clears everything above the low 12 bits of every word.
fn clear_marks(arr: &mut [u16]) {
    for word in arr.iter_mut() {
        *word &= MASK_12BIT;
    }
}

/// Sorts marked words to the front and records the swaps.
fn sort(arr: &mut [u16], transcript: &mut [u8]) {
    assert!(arr.len().is_power_of_two() && arr.len() >= MIN_LEN);
    assert_eq!(transcript.len(), transcript_len(arr.len()));

    let mut t_idx = 0;
    for (k, j) in stages(arr.len()) {
        if j >= 8 {
            stage_vec128_bitonic(arr, k, j, transcript, &mut t_idx);
        } else {
            stage_vec128_inreg_bitonic(arr, k, j, transcript, &mut t_idx);
        }
    }
}

/// Sorts marked words to the front without recording the swaps.
fn sort_without_transcript(arr: &mut [u16]) {
    assert!(arr.len().is_power_of_two() && arr.len() >= MIN_LEN);

    for (k, j) in stages(arr.len()) {
        if j >= 8 {
            stage_vec128_bitonic_no_transcript(arr, k, j);
        } else {
            stage_vec128_inreg_bitonic_no_transcript(arr, k, j);
        }
    }
}

/// Reverts [`sort`] using its transcript.
fn unsort(arr: &mut [u16], transcript: &[u8]) {
    assert!(arr.len().is_power_of_two() && arr.len() >= MIN_LEN);
    assert_eq!(transcript.len(), transcript_len(arr.len()));

    let per_stage = arr.len() / 16;
    let mut stage_idx = stage_count(arr.len());
    for (_, j) in stages(arr.len()).rev() {
        stage_idx -= 1;
        let base = stage_idx * per_stage;
        if j >= 8 {
            stage_vec128_bitonic_undo(arr, j, transcript, base);
        } else {
            stage_vec128_inreg_bitonic_undo(arr, j, transcript, base);
        }
    }
}

/// Copies `words` into a power-of-two sized buffer padded with words that are never valid.
fn padded_copy(words: &[u16]) -> Vec<u16> {
    let padded_len = words.len().next_power_of_two().max(MIN_LEN);
    let mut arr = Vec::with_capacity(padded_len);
    arr.extend_from_slice(words);
    arr.resize(padded_len, 4095);
    arr
}

/// Memory pattern model constant-time vector encoding using vectorized bitonic sorting.
///
/// Counterpart of [`super::encode_vector_mem_sec`] with `STABLE = false`. For
/// masks of at least nine words the output is identical to that variant.
pub fn encode_vector_mem_sec(data: &[u16], mask: &[u16]) -> CtOption<Vec<u16>> {
    let mut output = vec![0u16; mask.len()];
    if data.is_empty() {
        output.clone_from_slice(mask);
        return CtOption::new(output, Choice::TRUE);
    }
    if mask.len() < data.len() {
        output.clone_from_slice(mask);
        return CtOption::new(output, Choice::FALSE);
    }

    let mut arr = padded_copy(mask);
    let mut transcript = vec![0u8; transcript_len(arr.len())];

    mark_valid(&mut arr);
    sort(&mut arr, &mut transcript);
    let success = (arr[data.len() - 1] >> 15).ct_eq(&1);
    arr[..data.len()].clone_from_slice(data);
    unsort(&mut arr, &transcript);
    clear_marks(&mut arr);

    output.copy_from_slice(&arr[..mask.len()]);

    CtOption::new(output, success)
}

/// Memory pattern model constant-time vector decoding using vectorized bitonic sorting.
///
/// Counterpart of [`super::decode_vector_mem_sec`] with `STABLE = false`.
pub fn decode_vector_mem_sec(output: &[u16], data_len: usize) -> CtOption<Vec<u16>> {
    let mut data = vec![0u16; data_len];
    if data_len == 0 {
        return CtOption::new(data, Choice::TRUE);
    }
    if output.len() < data_len {
        return CtOption::new(data, Choice::FALSE);
    }

    let mut arr = padded_copy(output);

    mark_valid(&mut arr);
    sort_without_transcript(&mut arr);
    let success = (arr[data_len - 1] >> 15).ct_eq(&1);

    for (out_item, &arr_item) in data.iter_mut().zip(arr[..data_len].iter()) {
        let is_valid = (arr_item >> 15).ct_eq(&1);
        *out_item = 0u16.ct_select(&(arr_item & MASK_12BIT), is_valid);
    }

    CtOption::new(data, success)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn random_words(state: &mut u64, len: usize, bound: u64) -> Vec<u16> {
        (0..len)
            .map(|_| {
                *state ^= *state << 13;
                *state ^= *state >> 7;
                *state ^= *state << 17;
                (*state % bound) as u16
            })
            .collect()
    }

    #[test]
    fn matches_scalar_unstable() {
        let mut state = 0x9E37_79B9_7F4A_7C15u64;
        for (data_len, mask_len) in [(1, 16), (5, 40), (256, 400), (1024, 1400)] {
            let mask = random_words(&mut state, mask_len, 4096);
            let data = random_words(&mut state, data_len, u64::from(Q));

            let fast = encode_vector_mem_sec(&data, &mask).into_option();
            let reference =
                crate::inv_rej_sampling::encode_vector_mem_sec::<false>(&data, &mask).into_option();
            assert_eq!(fast, reference);

            if let Some(encoded) = fast {
                let decoded = decode_vector_mem_sec(&encoded, data_len).into_option();
                assert_eq!(decoded, Some(data.clone()));

                let reference =
                    crate::inv_rej_sampling::decode_vector_mem_sec::<false>(&encoded, data_len)
                        .into_option();
                assert_eq!(reference, Some(data));
            }
        }
    }
}
