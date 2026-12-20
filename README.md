# pq-pake

Research on improving the performance of post-quantum KEM-based PAKE protocols, in particular on modifications of the Kemeleon algorithm and the OQUAKE protocol.

## Background

The OQUAKE protocol authenticates a key exchange with a password: the client sends a KEM public key protected by the password, and the server replies with a KEM ciphertext. For an eavesdropper to be unable to test password guesses against a recorded exchange, the public key must be indistinguishable from a random byte string. ML-KEM does not have this property, so it needs an additional encoding. The standard solution is Kemeleon, which turns a public key into a byte string indistinguishable from uniformly random.

Kemeleon relies on big-integer arithmetic. This is hard to vectorize, and general-purpose implementations are not constant-time. As a result, the encoder is slower than the rest of ML-KEM and harder to implement securely.

## Goal

The goal of this repository is to find out whether key encoding can be made faster, simpler and constant-time, without losing the security properties the protocol requires. The repository examines alternatives to Kemeleon and their trade-offs, mainly running time, key size and the possibility of an encoding failure.

## Approaches under study

- **Inverse rejection sampling.** The key coefficients are injected at suitable positions of a random bit mask, instead of being packed into a large integer. Encoding runs in constant time and needs no big-integer arithmetic, at the cost of a larger key and a non-zero failure probability. There are two variants: a single-pass one, secure in the program counter (PC) model, and one using a sorting network, which is also secure against cache attacks.
- **Masking in the native domain.** The key is masked by modular addition in ℤ_q, where ML-KEM naturally lives, instead of by bitwise XOR. Encoding cannot fail and the key size does not change. The main difficulty is generating, from a password-derived secret, a stream of uniform elements of ℤ_q in a way that resists side channels.

## Contents

- Reference implementations and benchmarks comparing Kemeleon with the alternatives under study.
- A description of the inverse sampling method, with a proof of the output distribution and a security analysis in the PC and MEM models.
- A Lean 4 formalization of the output distribution for inverse rejection sampling.

## Status

Experimental research project. The code has not been audited and should not be used in production.
