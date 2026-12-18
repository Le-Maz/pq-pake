//! Inverse Rejection Sampling
//!
//! This module provides a reference implementation of an inverse rejection sampling scheme.
//! The scheme is utilized for embedding uniform data in near-uniform sequences over a domain where traditional data packing cannot be applied.
//!
//! This code embeds ML-KEM prime field `q = 3329` into a vector of 12-bit integers.

use std::iter::repeat;

use ctutils::{Choice, CtEq, CtGt, CtLt, CtOption, CtSelect};

pub mod simd;

/// Calculates the number of comparators in a bitonic sorting network of size `m`.
pub const fn comparator_count(m: usize) -> usize {
    if m == 0 {
        return 0;
    }
    (m / 2) * m.ilog2() as usize * (m.ilog2() as usize + 1) / 2
}

/// Generates a sequence of comparator index pairs for a Bitonic sorting network of size `m`.
#[inline]
pub fn comparator_iter(m: usize) -> impl DoubleEndedIterator<Item = (usize, usize)> {
    assert!(m.is_power_of_two());

    (1..=m.ilog2()).flat_map(move |stage| {
        let k = 1 << stage;

        (0..stage).flat_map(move |step| {
            let j = 1 << (stage - 1 - step);

            (0..m).flat_map(move |i| {
                ((i & j) == 0).then(|| {
                    let l = i | j;
                    let dir = (i & k) == 0;

                    if dir { (i, l) } else { (l, i) }
                })
            })
        })
    })
}

/// Memory pattern model constant-time sorting array using the Bitonic sort network.
#[inline]
pub fn sort<const STABLE: bool>(arr: &mut [u16], transcript: &mut [Choice]) {
    assert!(arr.len().is_power_of_two());
    assert_eq!(transcript.len(), comparator_count(arr.len()));

//! Inverse Rejection Sampling
//!
//! This module provides a reference implementation of an inverse rejection sampling scheme.
//! The scheme is utilized for embedding uniform data in near-uniform sequences over a domain where traditional data packing cannot be applied.
//!
//! This code embeds ML-KEM prime field `q = 3329` into a vector of 12-bit integers.

use std::iter::repeat;

use ctutils::{Choice, CtEq, CtGt, CtLt, CtOption, CtSelect};

pub mod simd;

/// Calculates the number of comparators in a bitonic sorting network of size `m`.
pub const fn comparator_count(m: usize) -> usize {
    if m == 0 {
        return 0;
    }
    (m / 2) * m.ilog2() as usize * (m.ilog2() as usize + 1) / 2
}

/// Generates a sequence of comparator index pairs for a Bitonic sorting network of size `m`.
#[inline]
pub fn comparator_iter(m: usize) -> impl DoubleEndedIterator<Item = (usize, usize)> {
    assert!(m.is_power_of_two());

    (1..=m.ilog2()).flat_map(move |stage| {
        let k = 1 << stage;

        (0..stage).flat_map(move |step| {
            let j = 1 << (stage - 1 - step);

            (0..m).flat_map(move |i| {
                ((i & j) == 0).then(|| {
                    let l = i | j;
                    let dir = (i & k) == 0;

                    if dir { (i, l) } else { (l, i) }
                })
            })
        })
    })
}

/// Memory pattern model constant-time sorting array using the Bitonic sort network.
#[inline]
pub fn sort<const STABLE: bool>(arr: &mut [u16], transcript: &mut [Choice]) {
    assert!(arr.len().is_power_of_two());
    assert_eq!(transcript.len(), comparator_count(arr.len()));

    let mut idx_tracker: Vec<usize> = if STABLE {
        (0..arr.len()).collect()
    } else {
        Vec::new()
    };

    let comparators = comparator_iter(arr.len());
    for (transcript_slot, (lhs_idx, rhs_idx)) in transcript.iter_mut().zip(comparators) {
        let [lhs_val, rhs_val] = arr.get_disjoint_mut([lhs_idx, rhs_idx]).unwrap();
        let (lhs_key, rhs_key) = (!lhs_val.ct_lt(&3329), !rhs_val.ct_lt(&3329));
        let mut should_swap = lhs_key & (!rhs_key);
        if STABLE {
            let keys_equal = lhs_key.ct_eq(&rhs_key);
            let [lhs_real_idx, rhs_real_idx] =
                idx_tracker.get_disjoint_mut([lhs_idx, rhs_idx]).unwrap();
            should_swap |= keys_equal & lhs_real_idx.ct_gt(&rhs_real_idx);
            lhs_real_idx.ct_swap(rhs_real_idx, should_swap);
        }
        lhs_val.ct_swap(rhs_val, should_swap);
        *transcript_slot = should_swap;
    }
}

/// Memory pattern model constant-time sorting array that ignores the swap transcript.
#[inline]
pub fn sort_without_transcript<const STABLE: bool>(arr: &mut [u16]) {
    assert!(arr.len().is_power_of_two());

    let mut idx_tracker: Vec<usize> = if STABLE {
        (0..arr.len()).collect()
    } else {
        Vec::new()
    };

    let comparators = comparator_iter(arr.len());
    for (lhs_idx, rhs_idx) in comparators {
        let [lhs_val, rhs_val] = arr.get_disjoint_mut([lhs_idx, rhs_idx]).unwrap();
        let (lhs_key, rhs_key) = (!lhs_val.ct_lt(&3329), !rhs_val.ct_lt(&3329));
        let mut should_swap = lhs_key & (!rhs_key);
        if STABLE {
            let keys_equal = lhs_key.ct_eq(&rhs_key);
            let [lhs_real_idx, rhs_real_idx] =
                idx_tracker.get_disjoint_mut([lhs_idx, rhs_idx]).unwrap();
            should_swap |= keys_equal & lhs_real_idx.ct_gt(&rhs_real_idx);
            lhs_real_idx.ct_swap(rhs_real_idx, should_swap);
        }
        lhs_val.ct_swap(rhs_val, should_swap);
    }
}

/// Memory pattern model constant-time unsorting.
#[inline]
pub fn unsort(arr: &mut [u16], transcript: &[Choice]) {
    assert!(arr.len().is_power_of_two());
    assert_eq!(transcript.len(), comparator_count(arr.len()));
    let comparators_rev = comparator_iter(arr.len()).rev();
    for (&should_swap, (lhs_idx, rhs_idx)) in transcript.iter().rev().zip(comparators_rev) {
        let [lhs_val, rhs_val] = arr.get_disjoint_mut([lhs_idx, rhs_idx]).unwrap();
        lhs_val.ct_swap(rhs_val, should_swap);
    }
}

/// Program-counter model constant-time vector encoding.
pub fn encode_vector_pc_sec(data: &[u16], mask: &[u16]) -> CtOption<Vec<u16>> {
    let mut output = vec![0u16; mask.len()];
    if data.len() == 0 {
        output.clone_from_slice(mask);
        return CtOption::new(output, Choice::TRUE);
    }

    let mut data_cur = 0;
    for (&mask_item, output_item) in mask.iter().zip(output.iter_mut()) {
        let has_data = !data.len().ct_eq(&data_cur);
        let safe_data_cur = (data.len() - 1).ct_select(&data_cur, has_data);
        debug_assert!(safe_data_cur < data.len());
        // SAFETY: `data` is non-empty and `safe_data_cur <= data.len() - 1`.
        let data_item = unsafe { *data.get_unchecked(safe_data_cur) };
        let use_data = mask_item.ct_lt(&3329) & has_data;
        *output_item = mask_item.ct_select(&data_item, use_data);
        data_cur = data_cur.ct_select(&(data_cur + 1), use_data);
    }
    CtOption::new(output, data.len().ct_eq(&data_cur))
}

/// Memory pattern model constant-time vector encoding free of cache attacks.
pub fn encode_vector_mem_sec<const STABLE: bool>(data: &[u16], mask: &[u16]) -> CtOption<Vec<u16>> {
    let mut output = vec![0u16; mask.len()];
    if data.len() == 0 {
        output.clone_from_slice(mask);
        return CtOption::new(output, Choice::TRUE);
    }
    if mask.len() < data.len() {
        output.clone_from_slice(mask);
        return CtOption::new(output, Choice::FALSE);
    }

    let padded_len = mask.len().next_power_of_two();
    let mut arr = Vec::with_capacity(padded_len);
    let mut transcript = vec![Choice::FALSE; comparator_count(padded_len)];

    arr.extend_from_slice(mask);
    arr.extend(repeat(4095).take(padded_len - mask.len()));

    sort::<STABLE>(&mut arr, &mut transcript);
    let success = arr[data.len() - 1].ct_lt(&3329);
    arr[..data.len()].clone_from_slice(data);
    unsort(&mut arr, &transcript);

    output.clone_from_slice(&arr[..mask.len()]);

    CtOption::new(output, success)
}

/// Program-counter model constant-time vector decoding.
pub fn decode_vector_pc_sec(output: &[u16], data_len: usize) -> CtOption<Vec<u16>> {
    let mut data = vec![0u16; data_len];
    if data_len == 0 {
        return CtOption::new(data, Choice::TRUE);
    }
    if output.len() < data_len {
        return CtOption::new(data, Choice::FALSE);
    }

    let mut data_cur = 0;
    for &output_item in output.iter() {
        let is_valid = output_item.ct_lt(&3329);
        let has_space = !data_len.ct_eq(&data_cur);

        let safe_data_cur = (data_len - 1).ct_select(&data_cur, has_space);
        debug_assert!(safe_data_cur < data.len());
        // SAFETY: `data_len > 0` and `safe_data_cur <= data_len - 1`.
        let slot = unsafe { data.get_unchecked_mut(safe_data_cur) };

        let write_data = is_valid & has_space;
        *slot = slot.ct_select(&output_item, write_data);

        data_cur = data_cur.ct_select(&(data_cur + 1), write_data);
    }

    CtOption::new(data, data_len.ct_eq(&data_cur))
}

/// Memory pattern model constant-time vector decoding.
#[inline]
pub fn decode_vector_mem_sec<const STABLE: bool>(
    output: &[u16],
    data_len: usize,
) -> CtOption<Vec<u16>> {
    let mut data = vec![0u16; data_len];
    if data_len == 0 {
        return CtOption::new(data, Choice::TRUE);
    }
    if output.len() < data_len {
        return CtOption::new(data, Choice::FALSE);
    }

    let padded_len = output.len().next_power_of_two();
    let mut arr = Vec::with_capacity(padded_len);

    arr.extend_from_slice(output);
    arr.extend(repeat(4095).take(padded_len - output.len()));

    sort_without_transcript::<STABLE>(&mut arr);
    let success = arr[data_len - 1].ct_lt(&3329);

    for (out_item, &arr_item) in data.iter_mut().zip(arr[..data_len].iter()) {
        let is_valid = arr_item.ct_lt(&3329);
        *out_item = 0.ct_select(&arr_item, is_valid);
    }

    CtOption::new(data, success)
}
    let mut idx_tracker: Vec<usize> = if STABLE {
        (0..arr.len()).collect()
    } else {
        Vec::new()
    };

    let comparators = comparator_iter(arr.len());
    for (transcript_slot, (lhs_idx, rhs_idx)) in transcript.iter_mut().zip(comparators) {
        let [lhs_val, rhs_val] = arr.get_disjoint_mut([lhs_idx, rhs_idx]).unwrap();
        let (lhs_key, rhs_key) = (!lhs_val.ct_lt(&3329), !rhs_val.ct_lt(&3329));
        let mut should_swap = lhs_key & (!rhs_key);
        if STABLE {
            let keys_equal = lhs_key.ct_eq(&rhs_key);
            let [lhs_real_idx, rhs_real_idx] =
                idx_tracker.get_disjoint_mut([lhs_idx, rhs_idx]).unwrap();
            should_swap |= keys_equal & lhs_real_idx.ct_gt(&rhs_real_idx);
            lhs_real_idx.ct_swap(rhs_real_idx, should_swap);
        }
        lhs_val.ct_swap(rhs_val, should_swap);
        *transcript_slot = should_swap;
    }
}

/// Memory pattern model constant-time sorting array that ignores the swap transcript.
#[inline]
pub fn sort_without_transcript<const STABLE: bool>(arr: &mut [u16]) {
    assert!(arr.len().is_power_of_two());

    let mut idx_tracker: Vec<usize> = if STABLE {
        (0..arr.len()).collect()
    } else {
        Vec::new()
    };

    let comparators = comparator_iter(arr.len());
    for (lhs_idx, rhs_idx) in comparators {
        let [lhs_val, rhs_val] = arr.get_disjoint_mut([lhs_idx, rhs_idx]).unwrap();
        let (lhs_key, rhs_key) = (!lhs_val.ct_lt(&3329), !rhs_val.ct_lt(&3329));
        let mut should_swap = lhs_key & (!rhs_key);
        if STABLE {
            let keys_equal = lhs_key.ct_eq(&rhs_key);
            let [lhs_real_idx, rhs_real_idx] =
                idx_tracker.get_disjoint_mut([lhs_idx, rhs_idx]).unwrap();
            should_swap |= keys_equal & lhs_real_idx.ct_gt(&rhs_real_idx);
            lhs_real_idx.ct_swap(rhs_real_idx, should_swap);
        }
        lhs_val.ct_swap(rhs_val, should_swap);
    }
}

/// Memory pattern model constant-time unsorting.
#[inline]
pub fn unsort(arr: &mut [u16], transcript: &[Choice]) {
    assert!(arr.len().is_power_of_two());
    assert_eq!(transcript.len(), comparator_count(arr.len()));
    let comparators_rev = comparator_iter(arr.len()).rev();
    for (&should_swap, (lhs_idx, rhs_idx)) in transcript.iter().rev().zip(comparators_rev) {
        let [lhs_val, rhs_val] = arr.get_disjoint_mut([lhs_idx, rhs_idx]).unwrap();
        lhs_val.ct_swap(rhs_val, should_swap);
    }
}

/// Program-counter model constant-time vector encoding.
pub fn encode_vector_pc_sec(data: &[u16], mask: &[u16]) -> CtOption<Vec<u16>> {
    let mut output = vec![0u16; mask.len()];
    if data.len() == 0 {
        output.clone_from_slice(mask);
        return CtOption::new(output, Choice::TRUE);
    }

    let mut data_cur = 0;
    for (&mask_item, output_item) in mask.iter().zip(output.iter_mut()) {
