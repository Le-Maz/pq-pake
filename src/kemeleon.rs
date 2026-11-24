//! A Kemeleon implementation using [`crypto_bigint`].
//!
//! ## Note on `crypto_bigint` Operations
//! - Multiplication natively handles operands of differing sizes.

use crypto_bigint::{
    CtLt, CtSelect, Limb, NonZero, NonZeroLimb, NonZeroUint, One, Random, U128, Uint, Zero,
};
use rand::CryptoRng;

/// Representation of a coefficient in the ring `Z_q`, where `q = 3329`.
///
/// Uses a single cryptographic limb, which is also sufficient to represent
/// the modulus `q` itself. Values are not automatically reduced modulo `q`.
pub type ZqUint = Uint<1>;

/// Fixed byte length for the encoded output vector.
pub const RQ_BYTES: usize = 384;

/// Number of limbs required to represent the data.
pub const RQ_LIMBS: usize = RQ_BYTES.div_ceil(Limb::BYTES);

/// Representation of polynomial ring elements as a single large integer.
pub type RqUint = Uint<RQ_LIMBS>;

/// Base modulus scalar for ML-KEM polynomials (3329).
const Q_U16: u16 = 3329;

/// Base modulus scalar represented as a crypto_bigint limb.
const Q_LIMB: Limb = Limb::from_u16(Q_U16);

/// Non-zero representation of the base modulus scalar for division operations.
const NONZERO_Q_LIMB: NonZero<Limb> = NonZeroLimb::new_unwrap(Q_LIMB);

/// Base modulus represented as a ZqUint.
const Q_ZQ_UINT: ZqUint = ZqUint::from_u16(Q_U16);

/// Total number of possible polynomial evaluations (3329^256).
pub const Q_N: RqUint = RqUint::from_be_slice(&[
    0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 186, 200, 176, 1, 37, 255, 192, 79, 50, 33, 205, 207, 176, 235,
    114, 93, 177, 137, 195, 254, 55, 86, 10, 59, 131, 37, 98, 36, 30, 94, 131, 26, 4, 107, 6, 218,
    128, 7, 46, 76, 134, 74, 112, 103, 202, 145, 73, 160, 70, 227, 172, 54, 25, 241, 35, 211, 58,
    181, 121, 20, 103, 105, 198, 79, 32, 53, 73, 57, 73, 217, 79, 101, 248, 22, 178, 7, 131, 186,
    192, 141, 41, 58, 229, 49, 234, 98, 61, 153, 246, 16, 207, 114, 99, 234, 82, 15, 170, 178, 198,
    10, 3, 34, 166, 180, 201, 67, 110, 37, 130, 71, 4, 198, 100, 245, 103, 183, 27, 68, 42, 150,
    14, 6, 252, 62, 132, 202, 144, 212, 72, 154, 44, 137, 5, 99, 255, 164, 96, 63, 30, 194, 83,
    181, 84, 120, 235, 97, 246, 246, 101, 234, 83, 138, 186, 111, 77, 141, 240, 178, 148, 141, 158,
    248, 150, 181, 36, 7, 24, 233, 230, 241, 157, 229, 101, 104, 72, 100, 228, 172, 172, 251, 237,
    80, 145, 218, 21, 150, 157, 218, 173, 225, 179, 186, 124, 253, 139, 64, 234, 95, 39, 184, 224,
    124, 164, 57, 115, 78, 223, 136, 38, 232, 13, 248, 173, 255, 109, 162, 27, 19, 47, 255, 236,
    84, 12, 27, 152, 1, 227, 46, 212, 93, 55, 102, 171, 14, 146, 117, 187, 19, 120, 53, 95, 196,
    106, 107, 45, 127, 204, 73, 218, 130, 94, 193, 175, 152, 143, 42, 44, 162, 243, 14, 201, 85,
    215, 109, 0, 197, 215, 33, 61, 26, 18, 190, 148, 181, 3, 8, 139, 25, 220, 30, 115, 72, 146, 70,
    75, 99, 197, 1, 1, 51, 144, 16, 203, 131, 148, 185, 230, 64, 43, 174, 180, 241, 38, 156, 234,
    15, 145, 142, 160, 178, 128, 168, 126, 103, 206, 149, 166, 191, 75, 112, 240, 25, 100, 172,
    195, 251, 242, 193, 45, 87, 194, 69, 111, 162, 11, 132, 39, 226, 84, 127, 31, 223, 236, 145,
    252, 223, 66, 71, 197, 211, 35, 176, 55, 52, 6, 122, 192, 168, 159, 196, 151, 175, 147, 93, 82,
    87, 51, 20, 31, 27, 43, 141, 0, 1,
]);

/// Non-zero representation of the total possible polynomial evaluations.
const NONZERO_Q_N: NonZero<RqUint> = NonZeroUint::new_unwrap(Q_N);

/// The base multiplier quotient resulting from division of the maximum Uint value by Q_N.
pub const K: U128 = U128::from_be_slice(&[
    0, 0, 0, 0, 0, 0, 23, 219, 242, 237, 16, 161, 59, 16, 113, 12,
]);

/// The maximum remainder value resulting from division of the maximum Uint value by Q_N.
pub const R_MAX: RqUint = RqUint::from_be_slice(&[
    0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 176, 23, 240, 130, 11, 73, 18, 192, 80, 143, 121, 208, 241, 162,
    159, 26, 145, 197, 52, 73, 201, 21, 130, 171, 134, 153, 241, 40, 34, 180, 170, 51, 6, 208, 127,
    113, 171, 44, 16, 14, 167, 29, 107, 66, 151, 69, 158, 140, 48, 226, 205, 246, 206, 128, 174,
    171, 127, 40, 214, 28, 154, 42, 249, 118, 254, 158, 43, 162, 82, 70, 51, 237, 182, 103, 191,
    39, 130, 53, 221, 164, 29, 35, 34, 40, 205, 39, 171, 225, 93, 96, 154, 229, 4, 207, 174, 51,
    204, 112, 78, 241, 108, 192, 255, 77, 133, 134, 189, 202, 33, 165, 18, 10, 243, 163, 190, 186,
    181, 135, 88, 5, 50, 81, 224, 214, 188, 94, 226, 22, 122, 133, 116, 93, 49, 166, 95, 4, 68, 66,
    38, 73, 239, 241, 221, 185, 202, 16, 42, 66, 117, 153, 113, 223, 77, 5, 221, 230, 60, 190, 205,
    200, 26, 112, 233, 150, 57, 14, 95, 41, 245, 83, 149, 81, 72, 37, 55, 110, 183, 252, 224, 238,
    14, 153, 13, 113, 101, 33, 38, 107, 57, 215, 219, 180, 111, 128, 102, 245, 224, 81, 34, 248,
    186, 84, 202, 126, 165, 71, 73, 59, 139, 108, 126, 92, 145, 223, 238, 242, 229, 146, 61, 36,
    90, 191, 44, 138, 174, 76, 168, 191, 157, 185, 87, 92, 19, 232, 13, 56, 19, 134, 152, 239, 70,
    133, 80, 251, 91, 69, 97, 167, 115, 30, 163, 53, 143, 65, 235, 205, 123, 20, 168, 96, 9, 129,
    101, 160, 123, 231, 146, 30, 125, 253, 71, 235, 42, 43, 81, 32, 236, 250, 49, 244, 148, 21,
    215, 129, 187, 187, 251, 150, 239, 104, 191, 41, 95, 219, 203, 95, 79, 23, 30, 50, 58, 204,
    138, 177, 29, 236, 68, 80, 67, 98, 155, 17, 190, 217, 80, 236, 153, 134, 1, 249, 102, 140, 152,
    13, 91, 181, 132, 123, 157, 44, 214, 15, 12, 156, 180, 24, 53, 12, 30, 81, 213, 215, 241, 228,
    201, 197, 223, 2, 183, 30, 65, 112, 194, 194, 253, 164, 244, 71, 29, 9, 19, 176, 222, 131, 219,
    188, 93, 253, 68, 15, 125, 83, 142, 243,
]);

/// Evaluates the vector using Horner's method.
///
/// Coefficients are processed in reverse order, preserving the original
/// polynomial evaluation order.
pub fn accumulation(vector: &[u16; 256]) -> RqUint {
    let mut acc = RqUint::zero();

    for &coeff in vector.iter().rev() {
        acc = acc.wrapping_mul(&Q_ZQ_UINT);

        let coeff_uint = RqUint::from_u16(coeff);
        acc = acc.wrapping_add(&coeff_uint);
    }

    acc
}

/// Selects the range multiplier using precomputed bounds.
///
/// Returns `k` or `k + 1` depending on whether the accumulator exceeds
/// `r_max`. The selection is constant-time.
pub fn bound_selection(acc: &RqUint) -> U128 {
    let k_val = K;
    let is_gt = R_MAX.ct_lt(acc);
    let n_base = k_val.wrapping_add(&U128::one());

    U128::ct_select(&n_base, &k_val, is_gt)
}

/// Applies Lemire's fast range mapping using a random value.
///
/// Multiplies a uniformly random integer by `n` and uses the high half
/// of the product to compute the range offset.
pub fn lemire_fast_range<R: CryptoRng>(n: &U128, rng: &mut R) -> RqUint {
    let x = RqUint::random_from_rng(rng);
    let (_lo, hi) = x.widening_mul(n);

    Q_N.wrapping_mul(&hi)
}

/// Encodes an ML-KEM vector into a near-uniform binary string.
pub fn vector_encode_nr<R: CryptoRng>(vector: &[u16; 256], rng: &mut R) -> RqUint {
    let acc = accumulation(vector);
    let n = bound_selection(&acc);
    let offset = lemire_fast_range(&n, rng);

    acc.wrapping_add(&offset)
}

/// Decodes a near-uniform binary string back into an ML-KEM vector.
///
/// Extracts coefficients sequentially via division by the base modulus.
pub fn vector_decode_nr(acc: &RqUint) -> [u16; 256] {
    let mut acc = *acc % NONZERO_Q_N;
    let mut vector = [0u16; 256];
    for coeff in vector.iter_mut() {
        let rem: Limb;
        (acc, rem) = acc.div_rem_limb(NONZERO_Q_LIMB);
        *coeff = rem.0 as u16;
    }
    vector
}

#[cfg(test)]
mod tests {
    use super::*;
    use crypto_bigint::NonZeroUint;
    use rand::{RngExt, rngs::ThreadRng};

    /// Calculates precomputed maximum bounds dynamically for verification purposes.
    const fn calculate_precomputed_bounds() -> (RqUint, U128, RqUint) {
        let mut q_n = RqUint::from_u8(1);
        let mut i = 0;

        while i < 256 {
            q_n = q_n.wrapping_mul(&ZqUint::from_u16(3329));
            i += 1;
        }

        let max = RqUint::MAX;
        let nonzero_q_n = NonZeroUint::new_unwrap(q_n);
        let (k, r_max) = max.div_rem(&nonzero_q_n);

        (q_n, k.resize(), r_max)
    }

    /// Asserts that hardcoded constants match the dynamically calculated precomputed bounds.
    #[test]
    fn verify_hardcoded_bounds() {
        let (expected_q_n, expected_k, expected_r_max) = calculate_precomputed_bounds();

        assert_eq!(
            Q_N,
            expected_q_n,
            "\n[!] Q_N mismatch. Replace `Q_N` BE bytes with:\n{:?}",
            expected_q_n.to_be_bytes()
        );

        assert_eq!(
            K,
            expected_k,
            "\n[!] K mismatch. Replace `K` BE bytes with:\n{:?}",
            expected_k.to_be_bytes()
        );

        assert_eq!(
            R_MAX,
            expected_r_max,
            "\n[!] R_MAX mismatch. Replace `R_MAX` BE bytes with:\n{:?}",
            expected_r_max.to_be_bytes()
        );
    }

    /// Verifies the round-trip integrity of the encoding and decoding processes.
    ///
    /// Generates a valid vector with uniformly random coefficients modulo `q`,
    /// encodes the vector into a near-uniform binary string, and asserts that
    /// the subsequent decoding operation recovers the original input vector exactly.
    #[test]
    fn encode_decode_round_trip() {
        let mut rng = ThreadRng::default();

        let original_vector: [u16; 256] = [0u16; 256].map(|_| rng.random_range(0..3329));

        let encoded = vector_encode_nr(&original_vector, &mut rng);
        let decoded = vector_decode_nr(&encoded);

        assert_eq!(original_vector, decoded);
    }
}
