#![feature(test)]

extern crate test;

use pq_pake::kemeleon::{vector_decode_nr, vector_encode_nr};
use rand::{RngExt, rngs::ThreadRng};
use test::{Bencher, black_box};

#[bench]
fn bench_vector_encode_nr(b: &mut Bencher) {
    let mut rng = ThreadRng::default();
    let vector: [u16; 256] = [0u16; 256].map(|_| rng.random_range(0..3329));

    b.iter(|| {
        for _ in 0..4 {
            black_box(vector_encode_nr(black_box(&vector), &mut rng));
        }
    });
}

#[bench]
fn bench_vector_decode_nr(b: &mut Bencher) {
    let mut rng = ThreadRng::default();
    let vector: [u16; 256] = [0u16; 256].map(|_| rng.random_range(0..3329));
    let encoded = vector_encode_nr(&vector, &mut rng);

    b.iter(|| {
        for _ in 0..4 {
            black_box(vector_decode_nr(black_box(&encoded)));
        }
    });
}
