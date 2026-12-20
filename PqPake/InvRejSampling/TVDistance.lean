import PqPake.InvRejSampling.Distribution

namespace InvRejSampling

variable {n k : Nat}

/-- Odległość całkowitoprzedziałowa (total variation) dwóch rozkładów na zbiorze skończonym:
połowa normy `ℓ¹` różnicy funkcji masy. -/
noncomputable def tvDistance {α : Type*} [Fintype α] (P Q : PMF α) : ℝ :=
  (1 / 2) * ∑ a, |(P a).toReal - (Q a).toReal|

/-- Rozkład jednostajny na ciągach `Vector (Fin (2 ^ b)) n`, widziany jako rozkład na `Option`
(cała masa leży na wartościach `some _`). -/
noncomputable def uniformMasks (n b : Nat) : PMF (Option (Vector (Fin (2 ^ b)) n)) :=
  (PMF.uniformOfFintype (Vector (Fin (2 ^ b)) n)).map some

theorem uniformMasks_none (n b : Nat) : (uniformMasks n b none).toReal = 0 := by
  unfold uniformMasks
  rw [PMF.map_apply]
  simp

theorem uniformMasks_some (n b : Nat) (y : Vector (Fin (2 ^ b)) n) :
    (uniformMasks n b (some y)).toReal = 1 / ((2 : ℝ) ^ b) ^ n := by
  unfold uniformMasks
  rw [PMF.map_apply, tsum_eq_single y]
  · rw [if_pos rfl, PMF.uniformOfFintype_apply, card_vector_pow_cast b n]
    simp
  · intro y' hy'
    rw [if_neg (fun h => hy' (Option.some.inj h).symm)]

/-- Liczba masek z mniej niż `k` pozycjami akceptowanymi, podzielona przez liczbę wszystkich
masek, to `failureRate`. -/
theorem card_pattern_count_lt_div (n k q b : Nat) (hq : q ≤ 2 ^ b) :
    ((Finset.univ.filter fun m : Vector (Fin (2 ^ b)) n =>
      (pattern q b m).count true < k).card : ℝ) * (1 / ((2 : ℝ) ^ b) ^ n) =
      (Selection.failureRate n k q b : ℝ) := by
  rw [card_pattern_count_lt_nat n k q b hq]
  unfold Selection.failureRate
  generalize (∑ t ∈ Finset.range k, Nat.choose n t * q ^ t * (2 ^ b - q) ^ (n - t)) = S
  push_cast
  ring

/-- Ogólny rachunek odległości całkowitoprzedziałowej na `Option V`. Jeśli `P` ma masę `f` na
`none`, a na `some y` ma masę `0` dla `y` spełniających `E` i `a` dla pozostałych, zaś `U` ma
masę `0` na `none` i `a` na każdym `some y`, to odległość jest równa `f`, o ile
`f = a * |{y | E y}|`. -/
theorem tvDistance_option_of_masses {V : Type} [Fintype V] (P U : PMF (Option V))
    (E : V → Prop) [DecidablePred E] (a f : ℝ) (ha : 0 ≤ a)
    (hP_none : (P none).toReal = f) (hU_none : (U none).toReal = 0)
    (hP_some : ∀ y, (P (some y)).toReal = if E y then 0 else a)
    (hU_some : ∀ y, (U (some y)).toReal = a)
    (hcard : ((Finset.univ.filter E).card : ℝ) * a = f) :
    tvDistance P U = f := by
  have hf : 0 ≤ f := by
    rw [← hcard]
    exact mul_nonneg (Nat.cast_nonneg _) ha
  have hterm : ∀ y : V,
      |(P (some y)).toReal - (U (some y)).toReal| = if E y then a else 0 := by
    intro y
    rw [hP_some, hU_some]
    split_ifs
    · rw [zero_sub, abs_neg, abs_of_nonneg ha]
    · rw [sub_self, abs_zero]
  have hsum : ∑ y : V, |(P (some y)).toReal - (U (some y)).toReal| = f := by
    calc ∑ y : V, |(P (some y)).toReal - (U (some y)).toReal|
        = ∑ y : V, (if E y then (1 : ℝ) else 0) * a := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hterm]
          split_ifs <;> simp
      _ = (∑ y : V, if E y then (1 : ℝ) else 0) * a := by
          rw [Finset.sum_mul]
      _ = f := by
          rw [Finset.sum_boole]
          exact hcard
  unfold tvDistance
  rw [Fintype.sum_option, hP_none, hU_none, hsum, sub_zero, abs_of_nonneg hf]
  ring

/-- Odległość całkowitoprzedziałowa rozkładu wyniku `encode` od rozkładu jednostajnego na
maskach jest równa prawdopodobieństwu porażki `failureRate`. -/
theorem Selection.tvDistance_encode_pmf_uniform (σ : Selection n k) (q b : Nat)
    (hq : q ≤ 2 ^ b) [NeZero q] :
    tvDistance (σ.encode_pmf q b hq) (uniformMasks n b) =
      (Selection.failureRate n k q b : ℝ) := by
  have hnone : ((σ.encode_pmf q b hq) none).toReal = (Selection.failureRate n k q b : ℝ) := by
    rw [σ.encode_pmf_none q b hq]
    apply ENNReal.toReal_ofReal
    rw [← card_pattern_count_lt_div n k q b hq]
    positivity
  have hsome : ∀ y : Vector (Fin (2 ^ b)) n,
      ((σ.encode_pmf q b hq) (some y)).toReal =
        if (pattern q b y).count true < k then 0 else 1 / ((2 : ℝ) ^ b) ^ n := by
    intro y
    rw [σ.encode_pmf_some q b hq y]
    split_ifs
    · simp
    · simp
  exact tvDistance_option_of_masses _ _
    (fun y : Vector (Fin (2 ^ b)) n => (pattern q b y).count true < k)
    (1 / ((2 : ℝ) ^ b) ^ n) _ (by positivity)
    hnone (uniformMasks_none n b) hsome (uniformMasks_some n b)
    (card_pattern_count_lt_div n k q b hq)

end InvRejSampling
