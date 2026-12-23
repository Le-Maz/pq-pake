#![feature(test)]

extern crate test;

use pq_pake::inv_rej_sampling::{
    decode_vector_mem_sec, decode_vector_pc_sec, encode_vector_mem_sec, encode_vector_pc_sec,
    simd::{
        decode_vector_mem_sec as decode_vector_mem_sec_simd,
        encode_vector_mem_sec as encode_vector_mem_sec_simd,
    },
};
use rand::{RngExt, rngs::ThreadRng};
use test::{Bencher, black_box};

/// Number of coefficients in an ML-KEM-1024 vector (4 polynomials).
const DATA_LEN: usize = 4 * 256;

/// Mask length keeping the encoding failure probability below 2^-128.
const MASK_LEN: usize = 1524;

/// Returns a random mask that can hold the random coefficient vector.
fn setup_benchmark_data(rng: &mut ThreadRng) -> ([u16; MASK_LEN], Vec<u16>) {
    let data: Vec<u16> = (0..DATA_LEN).map(|_| rng.random_range(0..3329)).collect();

    loop {
        let mask: [u16; MASK_LEN] = [0u16; MASK_LEN].map(|_| rng.random_range(0..4096));
        if mask.iter().filter(|&&m| m < 3329).count() >= DATA_LEN {
            return (mask, data);
        }
    }
}

#[bench]
fn bench_encode_vector_pc_sec(b: &mut Bencher) {
    let mut rng = ThreadRng::default();
    let (mask, data) = setup_benchmark_data(&mut rng);

    b.iter(|| black_box(encode_vector_pc_sec(black_box(&data), black_box(&mask))));
}

#[bench]
fn bench_encode_vector_mem_sec_stable(b: &mut Bencher) {
    let mut rng = ThreadRng::default();
    let (mask, data) = setup_benchmark_data(&mut rng);

    b.iter(|| {
        black_box(encode_vector_mem_sec::<true>(
            black_box(&data),
            black_box(&mask),
        ))
    });
}

#[bench]
fn bench_encode_vector_mem_sec_unstable(b: &mut Bencher) {
    let mut rng = ThreadRng::default();
    let (mask, data) = setup_benchmark_data(&mut rng);

    b.iter(|| {
        black_box(encode_vector_mem_sec::<false>(
            black_box(&data),
            black_box(&mask),
        ))
    });
}

#[bench]
fn bench_encode_vector_mem_sec_simd(b: &mut Bencher) {
    let mut rng = ThreadRng::default();
    let (mask, data) = setup_benchmark_data(&mut rng);

    b.iter(|| {
        black_box(encode_vector_mem_sec_simd(
            black_box(&data),
            black_box(&mask),
        ))
    });
}

#[bench]
fn bench_decode_vector_pc_sec(b: &mut Bencher) {
    let mut rng = ThreadRng::default();
    let (mask, data) = setup_benchmark_data(&mut rng);
    let encoded = encode_vector_pc_sec(&data, &mask).unwrap();

    b.iter(|| {
        black_box(decode_vector_pc_sec(
            black_box(&encoded),
            black_box(data.len()),
        ))
    });
}

#[bench]
fn bench_decode_vector_mem_sec_stable(b: &mut Bencher) {
    let mut rng = ThreadRng::default();
    let (mask, data) = setup_benchmark_data(&mut rng);
    let encoded = encode_vector_mem_sec::<true>(&data, &mask).unwrap();

    b.iter(|| {
        black_box(decode_vector_mem_sec::<true>(
            black_box(&encoded),
            black_box(data.len()),
        ))
    });
}

#[bench]
fn bench_decode_vector_mem_sec_unstable(b: &mut Bencher) {
    let mut rng = ThreadRng::default();
    let (mask, data) = setup_benchmark_data(&mut rng);
    let encoded = encode_vector_mem_sec::<false>(&data, &mask).unwrap();

    b.iter(|| {
        black_box(decode_vector_mem_sec::<false>(
            black_box(&encoded),
            black_box(data.len()),
        ))
    });
}

#[bench]
fn bench_decode_vector_mem_sec_simd(b: &mut Bencher) {
    let mut rng = ThreadRng::default();
    let (mask, data) = setup_benchmark_data(&mut rng);
    let encoded = encode_vector_mem_sec_simd(&data, &mask).unwrap();

    b.iter(|| {
        black_box(decode_vector_mem_sec_simd(
            black_box(&encoded),
            black_box(data.len()),
        ))
    });
}
