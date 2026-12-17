import PqPake.InvRejSampling.Defs
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.Distributions.Uniform

namespace InvRejSampling

variable {n k : Nat} (σ : Selection n k) (q b : Nat) (hq : q ≤ 2 ^ b) [NeZero q]

section VectorInstances

variable {m : Nat}

noncomputable instance : Fintype (Vector (Fin q) m) :=
  Fintype.ofInjective Vector.get fun x y hxy => by
    ext1 i hi
    exact congrFun hxy ⟨i, hi⟩

instance : Nonempty (Vector (Fin q) m) :=
  ⟨Vector.replicate m ⟨0, Nat.pos_of_neZero q⟩⟩

noncomputable instance : Fintype (Vector (Fin (2 ^ b)) m) :=
  Fintype.ofInjective Vector.get fun x y hxy => by
    ext1 i hi
    exact congrFun hxy ⟨i, hi⟩

instance : Nonempty (Vector (Fin (2 ^ b)) m) :=
  ⟨Vector.replicate m ⟨0, Nat.two_pow_pos b⟩⟩

end VectorInstances

noncomputable def Selection.encode_pmf : PMF (Option (Vector (Fin (2 ^ b)) n)) := do
  let x ← PMF.uniformOfFintype (Vector (Fin q) k)
  let m ← PMF.uniformOfFintype (Vector (Fin (2 ^ b)) n)
  return σ.encode q b hq x m

/-- Równoważność wektora z funkcją z indeksów. -/
def vectorEquivFn (α : Type) (m : Nat) : Vector α m ≃ (Fin m → α) where
  toFun := Vector.get
  invFun := Vector.ofFn
  left_inv v := by
    show Vector.ofFn v.get = v
    ext1 i hi
    simp [Vector.get]
  right_inv f := by
    show Vector.get (Vector.ofFn f) = f
    funext i
    simp [Vector.get]

/-- Dwa wektory są równe, gdy zgadzają się na każdym indeksie. -/
theorem vector_ext_get {α : Type} {m : Nat} {x y : Vector α m}
    (h : ∀ i, x.get i = y.get i) : x = y :=
  (vectorEquivFn α m).injective (funext h)

theorem get_ofFn' {α : Type} {m : Nat} (f : Fin m → α) (i : Fin m) :
    (Vector.ofFn f).get i = f i := by
  simp [Vector.get]

theorem get_set_self {α : Type} {m : Nat} (v : Vector α m) (i : Fin m) (a : α) :
    (v.set i.val a i.isLt).get i = a := by
  simp [Vector.get]

theorem get_set_ne {α : Type} {m : Nat} (v : Vector α m) (i j : Fin m) (a : α)
    (h : i ≠ j) : (v.set i.val a i.isLt).get j = v.get j := by
  have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
  simp [Vector.get, h']

/-- Liczba wektorów długości `m` o elementach z `α`. -/
theorem card_vector (α : Type) (m : Nat) [Fintype α] [Fintype (Vector α m)] :
    Fintype.card (Vector α m) = Fintype.card α ^ m := by
  rw [Fintype.card_congr (vectorEquivFn α m)]
  simp

theorem card_vector_fin_cast (a m : Nat) [NeZero a] :
    (Fintype.card (Vector (Fin a) m) : ENNReal) = (a : ENNReal) ^ m := by
  rw [card_vector (Fin a) m]
  simp

theorem card_vector_pow_cast (b m : Nat) :
    (Fintype.card (Vector (Fin (2 ^ b)) m) : ENNReal) = ((2 : ENNReal) ^ b) ^ m := by
  rw [card_vector (Fin (2 ^ b)) m]
  simp

theorem natCast_pow_ne_zero (a m : Nat) [NeZero a] : (a : ENNReal) ^ m ≠ 0 :=
  pow_ne_zero m (by exact_mod_cast NeZero.ne a)

theorem natCast_pow_ne_top (a m : Nat) : (a : ENNReal) ^ m ≠ ⊤ :=
  ENNReal.pow_ne_top (ENNReal.natCast_ne_top a)

theorem ennreal_aux1 (a c : ENNReal) (ha0 : a ≠ 0) (hat : a ≠ ⊤) :
    a⁻¹ * (c⁻¹ * a) = 1 / c := by
  rw [one_div, mul_comm c⁻¹ a, ← mul_assoc, ENNReal.inv_mul_cancel ha0 hat, one_mul]

theorem ennreal_aux2 (a c C : ENNReal) (ha0 : a ≠ 0) (hat : a ≠ ⊤) :
    a * (a⁻¹ * (c⁻¹ * C)) = C / c := by
  rw [← mul_assoc, ENNReal.mul_inv_cancel ha0 hat, one_mul, div_eq_mul_inv]
  exact mul_comm _ _

theorem foldl_set_get_of_notMem {α : Type} {n k : Nat} (p : Fin k → Fin n) (c : Fin k → α)
    (l : List (Fin k)) (i : Fin n) :
    ∀ acc : Vector α n, (∀ j ∈ l, p j ≠ i) →
      (l.foldl (fun acc j => acc.set (p j).val (c j) (p j).isLt) acc).get i = acc.get i := by
  induction l with
  | nil =>
    intro acc _
    rfl
  | cons j l ih =>
    intro acc h
    rw [List.foldl_cons, ih _ (fun j' hj' => h j' (by simp [hj']))]
    exact get_set_ne acc (p j) i (c j) (h j (by simp))

theorem foldl_set_get_of_mem {α : Type} {n k : Nat} (p : Fin k → Fin n)
    (hp : Function.Injective p) (c : Fin k → α) (l : List (Fin k)) :
    l.Nodup → ∀ j ∈ l, ∀ acc : Vector α n,
      (l.foldl (fun acc j => acc.set (p j).val (c j) (p j).isLt) acc).get (p j) = c j := by
  induction l with
  | nil =>
    intro _ j hj
    simp at hj
  | cons j0 l ih =>
    intro hl j hj acc
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hj with h | h
    · subst h
      have hnot : ∀ j' ∈ l, p j' ≠ p j := by
        intro j' hj' e
        have hj'j : j' = j := hp e
        exact (List.nodup_cons.mp hl).1 (by rw [← hj'j]; exact hj')
      rw [foldl_set_get_of_notMem p c l (p j) _ hnot]
      exact get_set_self acc (p j) (c j)
    · exact ih (List.nodup_cons.mp hl).2 j h _

/-- Wpisuje dane `d` w maskę `m` na pozycjach `p`. -/
def embed (p : Fin k → Fin n) (d : Vector (Fin q) k) (m : Vector (Fin (2 ^ b)) n) :
    Vector (Fin (2 ^ b)) n :=
  (List.finRange k).foldl
    (fun acc j => acc.set (p j).val (Fin.castLE hq (d.get j)) (p j).isLt) m

/-- Odczytuje z `m` wartości na pozycjach `p` jako elementy `Fin q`. -/
def readOut (p : Fin k → Fin n) (m : Vector (Fin (2 ^ b)) n) : Vector (Fin q) k :=
  Vector.ofFn fun j => ⟨(m.get (p j)).val % q, Nat.mod_lt _ (Nat.pos_of_neZero q)⟩

theorem readOut_get (p : Fin k → Fin n) (m : Vector (Fin (2 ^ b)) n) (j : Fin k) :
    ((readOut q b p m).get j).val = (m.get (p j)).val % q := by
  unfold readOut
  rw [get_ofFn']

omit [NeZero q] in
theorem embed_get_of_mem (p : Fin k → Fin n) (hp : Function.Injective p)
    (d : Vector (Fin q) k) (m : Vector (Fin (2 ^ b)) n) (j : Fin k) :
    (embed q b hq p d m).get (p j) = Fin.castLE hq (d.get j) :=
  foldl_set_get_of_mem p hp (fun j => Fin.castLE hq (d.get j)) (List.finRange k)
    (List.nodup_finRange k) j (List.mem_finRange j) m

omit [NeZero q] in
theorem embed_get_of_notMem (p : Fin k → Fin n) (d : Vector (Fin q) k)
    (m : Vector (Fin (2 ^ b)) n) (i : Fin n) (h : ∀ j, p j ≠ i) :
    (embed q b hq p d m).get i = m.get i :=
  foldl_set_get_of_notMem p (fun j => Fin.castLE hq (d.get j)) (List.finRange k) i m
    (fun j _ => h j)

omit [NeZero q] in
theorem lt_of_pattern_get {x : Vector (Fin (2 ^ b)) n} {i : Fin n}
    (h : (pattern q b x).get i = true) : (x.get i).val < q := by
  rw [pattern_get] at h
  exact of_decide_eq_true h

omit [NeZero q] in
/-- Osadzanie nie zmienia wzorca akceptacji, bo wpisywane wartości są mniejsze od `q`. -/
theorem pattern_embed (p : Fin k → Fin n) (hp : Function.Injective p)
    (d : Vector (Fin q) k) (m : Vector (Fin (2 ^ b)) n)
    (hacc : ∀ j, (pattern q b m).get (p j) = true) :
    pattern q b (embed q b hq p d m) = pattern q b m := by
  apply vector_ext_get
  intro i
  simp only [pattern_get]
  by_cases hex : ∃ j, p j = i
  · obtain ⟨j, rfl⟩ := hex
    rw [embed_get_of_mem q b hq p hp d m j]
    have h1 : decide ((m.get (p j)).val < q) = true := by
      have := hacc j
      rwa [pattern_get] at this
    have h2 : (Fin.castLE hq (d.get j)).val < q := by simp [(d.get j).isLt]
    rw [h1]
    exact decide_eq_true h2
  · push Not at hex
    rw [embed_get_of_notMem q b hq p d m i hex]

omit [NeZero q] in
theorem embed_embed (p : Fin k → Fin n) (hp : Function.Injective p) (d e : Vector (Fin q) k)
    (m : Vector (Fin (2 ^ b)) n) :
    embed q b hq p d (embed q b hq p e m) = embed q b hq p d m := by
  apply vector_ext_get
  intro i
  by_cases hex : ∃ j, p j = i
  · obtain ⟨j, rfl⟩ := hex
    have key : ∀ (d : Vector (Fin q) k) (m : Vector (Fin (2 ^ b)) n),
        (embed q b hq p d m).get (p j) = Fin.castLE hq (d.get j) :=
      fun d m => embed_get_of_mem q b hq p hp d m j
    simp only [key]
  · push Not at hex
    have key : ∀ (d : Vector (Fin q) k) (m : Vector (Fin (2 ^ b)) n),
        (embed q b hq p d m).get i = m.get i :=
      fun d m => embed_get_of_notMem q b hq p d m i hex
    simp only [key]

theorem embed_self (p : Fin k → Fin n) (hp : Function.Injective p)
    (y : Vector (Fin (2 ^ b)) n) (hy : ∀ j, (y.get (p j)).val < q) :
    embed q b hq p (readOut q b p y) y = y := by
  apply vector_ext_get
  intro i
  by_cases hex : ∃ j, p j = i
  · obtain ⟨j, rfl⟩ := hex
    rw [embed_get_of_mem q b hq p hp]
    apply Fin.ext
    change ((readOut q b p y).get j).val = (y.get (p j)).val
    rw [readOut_get]
    exact Nat.mod_eq_of_lt (hy j)
  · push Not at hex
    exact embed_get_of_notMem q b hq p _ _ i hex

omit [NeZero q] in
/-- Osadzenie danych zależy od selekcji tak, jak opisuje to definicja `encode`. -/
theorem Selection.encode_eq_some (d : Vector (Fin q) k) (m : Vector (Fin (2 ^ b)) n)
    (p : Fin k → Fin n) (h : σ.select (pattern q b m) = some p) :
    σ.encode q b hq d m = some (embed q b hq p d m) := by
  simp [Selection.encode, h, embed]

omit [NeZero q] in
/-- Osadzanie kończy się porażką dokładnie wtedy, gdy maska ma mniej niż `k` pozycji
akceptowanych. -/
theorem Selection.encode_eq_none_iff (d : Vector (Fin q) k) (m : Vector (Fin (2 ^ b)) n) :
    σ.encode q b hq d m = none ↔ (pattern q b m).count true < k := by
  rw [← σ.eq_none_iff (pattern q b m)]
  unfold Selection.encode
  cases σ.select (pattern q b m) <;> simp

omit [NeZero q] in
theorem Selection.exists_of_encode_eq_some {d : Vector (Fin q) k}
    {m y : Vector (Fin (2 ^ b)) n} (h : σ.encode q b hq d m = some y) :
    ∃ p, σ.select (pattern q b m) = some p ∧ y = embed q b hq p d m := by
  cases hs : σ.select (pattern q b m) with
  | none =>
    have hn := (σ.encode_eq_none_iff q b hq d m).mpr ((σ.eq_none_iff _).mp hs)
    rw [hn] at h
    exact absurd h (by simp)
  | some p =>
    refine ⟨p, rfl, ?_⟩
    rw [σ.encode_eq_some q b hq d m p hs] at h
    exact (Option.some.inj h).symm

omit [NeZero q] in
theorem Selection.count_of_encode_eq_some {d : Vector (Fin q) k}
    {m y : Vector (Fin (2 ^ b)) n} (h : σ.encode q b hq d m = some y) :
    k ≤ (pattern q b y).count true := by
  obtain ⟨p, hs, rfl⟩ := σ.exists_of_encode_eq_some q b hq h
  rw [pattern_embed q b hq p (σ.injective _ _ hs) d m (σ.accepted _ _ hs)]
  by_contra hlt
  have hn := (σ.eq_none_iff _).mpr (not_le.mp hlt)
  rw [hs] at hn
  simp at hn

omit [NeZero q] in
/-- Jeśli wynikiem jest `y` i selekcja dla `y` to `p`, to ta sama selekcja dotyczy maski,
a `y` powstaje przez osadzenie danych w masce na pozycjach `p`. -/
theorem Selection.encode_eq_some_unique {d : Vector (Fin q) k}
    {m y : Vector (Fin (2 ^ b)) n} {p : Fin k → Fin n}
    (hs : σ.select (pattern q b y) = some p) (h : σ.encode q b hq d m = some y) :
    σ.select (pattern q b m) = some p ∧ y = embed q b hq p d m := by
  obtain ⟨p', hs', hy'⟩ := σ.exists_of_encode_eq_some q b hq h
  have hpat : pattern q b y = pattern q b m := by
    rw [hy']
    exact pattern_embed q b hq p' (σ.injective _ _ hs') d m (σ.accepted _ _ hs')
  rw [hpat, hs'] at hs
  have hp' : p' = p := Option.some.inj hs
  subst hp'
  exact ⟨hs', hy'⟩

/-- Dane są jednoznacznie wyznaczone przez wynik i selekcję. -/
theorem Selection.eq_readOut_of_encode {d : Vector (Fin q) k}
    {m y : Vector (Fin (2 ^ b)) n} {p : Fin k → Fin n}
    (hs : σ.select (pattern q b y) = some p) (h : σ.encode q b hq d m = some y) :
    d = readOut q b p y := by
  obtain ⟨hsm, hy⟩ := σ.encode_eq_some_unique q b hq hs h
  have hp := σ.injective _ _ hsm
  apply vector_ext_get
  intro j
  apply Fin.ext
  have key := embed_get_of_mem q b hq p hp d m j
  rw [← hy] at key
  rw [readOut_get, key]
  exact (Nat.mod_eq_of_lt (d.get j).isLt).symm

/-- Rozkład wyniku jako suma po danych i maskach. -/
theorem Selection.encode_pmf_apply (r : Option (Vector (Fin (2 ^ b)) n)) :
    σ.encode_pmf q b hq r =
      ∑ x : Vector (Fin q) k,
        (Fintype.card (Vector (Fin q) k) : ENNReal)⁻¹ *
          ((Fintype.card (Vector (Fin (2 ^ b)) n) : ENNReal)⁻¹ *
            ((Finset.univ.filter fun m => r = σ.encode q b hq x m).card : ENNReal)) := by
  unfold Selection.encode_pmf
  simp only [bind, pure, PMF.bind_apply, PMF.pure_apply, PMF.uniformOfFintype_apply,
    tsum_fintype]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  congr 3
  ext y
  congr 1

def Selection.failureRate (n k q b : Nat) : Rat :=
  ((∑ t ∈ Finset.range k, Nat.choose n t * q ^ t * (2 ^ b - q) ^ (n - t) : ℕ) : Rat) / (2 ^ b) ^ n

/-- Zbiór pozycji, na których wartość jest mniejsza od `q`. -/
def acceptedSet {n N : Nat} (q : Nat) (f : Fin n → Fin N) : Finset (Fin n) :=
  Finset.univ.filter fun i => (f i).val < q

/-- Liczba `true` w `List.ofFn f` jako suma wskaźników. -/
theorem list_count_ofFn_true : ∀ (n : Nat) (f : Fin n → Bool),
    (List.ofFn f).count true = ∑ i, if f i = true then 1 else 0
  | 0, f => by simp
  | n + 1, f => by
    rw [List.ofFn_succ, Fin.sum_univ_succ, List.count_cons, list_count_ofFn_true n]
    by_cases h : f 0 = true <;> simp [h]
    omega

/-- Liczenie w `Array Bool` zgadza się z liczeniem w liście. -/
theorem array_count_true (as : Array Bool) : as.count true = as.toList.count true := by
  first
    | exact (Array.count_toList (a := true) (as := as)).symm
    | (cases as; simp)

theorem vector_count_ofFn {n : Nat} (f : Fin n → Bool) :
    (Vector.ofFn f).count true = (List.ofFn f).count true := by
  simp [Vector.count, array_count_true]

theorem count_true_ofFn {n : Nat} (f : Fin n → Bool) :
    (Vector.ofFn f).count true = ∑ i, if f i = true then 1 else 0 := by
  rw [vector_count_ofFn, list_count_ofFn_true]

/-- Liczba akceptowanych pozycji wzorca to rozmiar `acceptedSet`. -/
theorem count_pattern {n : Nat} (q b : Nat) (m : Vector (Fin (2 ^ b)) n) :
    (pattern q b m).count true = (acceptedSet q m.get).card := by
  unfold pattern acceptedSet
  rw [count_true_ofFn, Finset.card_filter]
  simp

/-- Liczba elementów `Fin N` mniejszych od `q`. -/
theorem card_fin_val_lt (q N : Nat) (hq : q ≤ N) :
    (Finset.univ.filter fun x : Fin N => x.val < q).card = q := by
  have himg : (Finset.univ.filter fun x : Fin N => x.val < q).image Fin.val
      = Finset.range q := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro h
      exact ⟨⟨m, lt_of_lt_of_le h hq⟩, h, rfl⟩
  have := Finset.card_image_of_injective
    (Finset.univ.filter fun x : Fin N => x.val < q) Fin.val_injective
  rw [himg, Finset.card_range] at this
  exact this.symm

/-- Liczba elementów `Fin N` niemniejszych od `q`. -/
theorem card_fin_val_ge (q N : Nat) :
    (Finset.univ.filter fun x : Fin N => ¬ x.val < q).card = N - q := by
  have himg : (Finset.univ.filter fun x : Fin N => ¬ x.val < q).image Fin.val
      = Finset.Ico q N := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Ico]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨not_lt.mp ha, a.isLt⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨m, h2⟩, not_lt.mpr h1, rfl⟩
  have := Finset.card_image_of_injective
    (Finset.univ.filter fun x : Fin N => ¬ x.val < q) Fin.val_injective
  rw [himg, Nat.card_Ico] at this
  exact this.symm

/-- Liczba funkcji `Fin n → Fin N`, których zbiór akceptowanych pozycji to dokładnie `S`. -/
theorem card_acceptedSet_fiber (n q N : Nat) (hq : q ≤ N) (S : Finset (Fin n)) :
    (Finset.univ.filter fun f : Fin n → Fin N => acceptedSet q f = S).card =
      q ^ S.card * (N - q) ^ (n - S.card) := by
  obtain ⟨A, hA⟩ : ∃ A : Finset (Fin N),
      A = Finset.univ.filter (fun x : Fin N => x.val < q) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset (Fin N),
      B = Finset.univ.filter (fun x : Fin N => ¬ x.val < q) := ⟨_, rfl⟩
  have hset : (Finset.univ.filter fun f : Fin n → Fin N => acceptedSet q f = S) =
      Fintype.piFinset (fun i => if i ∈ S then A else B) := by
    ext f
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    simp only [Finset.mem_univ, true_and]
    rw [Finset.ext_iff]
    refine forall_congr' fun i => ?_
    have hmem : i ∈ acceptedSet q f ↔ (f i).val < q := by simp [acceptedSet]
    rw [hmem]
    by_cases hi : i ∈ S
    · rw [if_pos hi, hA]
      simp [hi]
    · rw [if_neg hi, hB]
      simp [hi]
  have hA_card : A.card = q := by
    rw [hA]
    exact card_fin_val_lt q N hq
  have hB_card : B.card = N - q := by
    rw [hB]
    exact card_fin_val_ge q N
  have hterm : ∀ i : Fin n,
      (if i ∈ S then A else B).card = if i ∈ S then q else N - q := by
    intro i
    by_cases hi : i ∈ S
    · rw [if_pos hi, if_pos hi]
      exact hA_card
    · rw [if_neg hi, if_neg hi]
      exact hB_card
  have e1 : ∏ i ∈ S, (if i ∈ S then q else N - q) = q ^ S.card := by
    rw [Finset.prod_congr rfl
      (fun i hi => if_pos hi : ∀ i ∈ S, (if i ∈ S then q else N - q) = q)]
    exact Finset.prod_const q
  have e2 : ∏ i ∈ Sᶜ, (if i ∈ S then q else N - q) = (N - q) ^ (n - S.card) := by
    rw [Finset.prod_congr rfl
      (fun i hi => if_neg (Finset.mem_compl.mp hi) :
        ∀ i ∈ Sᶜ, (if i ∈ S then q else N - q) = N - q)]
    rw [Finset.prod_const, Finset.card_compl, Fintype.card_fin]
  rw [hset, Fintype.card_piFinset]
  refine (Finset.prod_congr rfl fun i _ => hterm i).trans ?_
  rw [← Finset.prod_mul_prod_compl S, e1, e2]

/-- Wersja dla funkcji: liczba funkcji z mniej niż `k` pozycjami akceptowanymi. -/
theorem card_fun_acceptedSet_lt (n k q N : Nat) (hq : q ≤ N) :
    (Finset.univ.filter fun f : Fin n → Fin N => (acceptedSet q f).card < k).card =
      ∑ t ∈ Finset.range k, Nat.choose n t * q ^ t * (N - q) ^ (n - t) := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ,
      ∀ t, g t = if t < k then q ^ t * (N - q) ^ (n - t) else 0 :=
    ⟨fun t => if t < k then q ^ t * (N - q) ^ (n - t) else 0, fun _ => rfl⟩
  -- rozbicie według zbioru akceptowanych pozycji
  have h1 : (Finset.univ.filter fun f : Fin n → Fin N => (acceptedSet q f).card < k).card =
      ∑ S : Finset (Fin n),
        ((Finset.univ.filter fun f : Fin n → Fin N => (acceptedSet q f).card < k).filter
          fun f => acceptedSet q f = S).card :=
    Finset.card_eq_sum_card_fiberwise (by intro _ _; simp)
  have h2 : ∀ S : Finset (Fin n),
      ((Finset.univ.filter fun f : Fin n → Fin N => (acceptedSet q f).card < k).filter
        fun f => acceptedSet q f = S).card = g S.card := by
    intro S
    rw [Finset.filter_filter, hg]
    by_cases hS : S.card < k
    · rw [if_pos hS, ← card_acceptedSet_fiber n q N hq S]
      exact congrArg Finset.card (Finset.filter_congr fun f _ =>
        ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hS, h⟩⟩)
    · rw [if_neg hS]
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      intro f _ h
      apply hS
      have h1 := h.1
      rw [h.2] at h1
      exact h1
  -- sumowanie po podzbiorach według mocy
  have h4 : ∑ S : Finset (Fin n), g S.card =
      ∑ m ∈ Finset.range (n + 1), n.choose m * g m := by
    have h : ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, g S.card =
        ∑ m ∈ Finset.range ((Finset.univ : Finset (Fin n)).card + 1),
          (Finset.univ : Finset (Fin n)).card.choose m • g m :=
      Finset.sum_powerset_apply_card g
    rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at h
    simp only [smul_eq_mul] at h
    exact h
  have hL : ∑ m ∈ Finset.range (n + 1), n.choose m * g m =
      ∑ m ∈ Finset.range (n + 1 + k), n.choose m * g m := by
    apply Finset.sum_subset
    · intro x hx
      rw [Finset.mem_range] at hx ⊢
      omega
    · intro x hx hnx
      rw [Finset.mem_range] at hx hnx
      have hlt : n < x := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, zero_mul]
  have hR : ∑ m ∈ Finset.range k, n.choose m * g m =
      ∑ m ∈ Finset.range (n + 1 + k), n.choose m * g m := by
    apply Finset.sum_subset
    · intro x hx
      rw [Finset.mem_range] at hx ⊢
      omega
    · intro x hx hnx
      rw [Finset.mem_range] at hx hnx
      have hk : ¬ x < k := hnx
      rw [hg, if_neg hk, mul_zero]
  calc (Finset.univ.filter fun f : Fin n → Fin N => (acceptedSet q f).card < k).card
      = ∑ S : Finset (Fin n),
        ((Finset.univ.filter fun f : Fin n → Fin N => (acceptedSet q f).card < k).filter
          fun f => acceptedSet q f = S).card := h1
    _ = ∑ S : Finset (Fin n), g S.card := Finset.sum_congr rfl fun S _ => h2 S
    _ = ∑ m ∈ Finset.range (n + 1), n.choose m * g m := h4
    _ = ∑ m ∈ Finset.range (n + 1 + k), n.choose m * g m := hL
    _ = ∑ m ∈ Finset.range k, n.choose m * g m := hR.symm
    _ = ∑ t ∈ Finset.range k, Nat.choose n t * q ^ t * (N - q) ^ (n - t) := by
        apply Finset.sum_congr rfl
        intro t ht
        have htk : t < k := Finset.mem_range.mp ht
        rw [hg, if_pos htk]
        exact (mul_assoc _ _ _).symm

/-- Wersja dla wektorów, w liczbach naturalnych. -/
theorem card_pattern_count_lt_nat (n k q b : Nat) (hq : q ≤ 2 ^ b) :
    (Finset.univ.filter fun m : Vector (Fin (2 ^ b)) n =>
      (pattern q b m).count true < k).card =
      ∑ t ∈ Finset.range k, Nat.choose n t * q ^ t * (2 ^ b - q) ^ (n - t) := by
  have hcard : (Finset.univ.filter fun m : Vector (Fin (2 ^ b)) n =>
        (pattern q b m).count true < k).card =
      (Finset.univ.filter fun f : Fin n → Fin (2 ^ b) =>
        (acceptedSet q f).card < k).card := by
    apply Finset.card_equiv (vectorEquivFn (Fin (2 ^ b)) n)
    intro m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [count_pattern]
    exact Iff.rfl
  rw [hcard]
  exact card_fun_acceptedSet_lt n k q (2 ^ b) hq

omit [NeZero q] in
/-- Liczba masek, w których jest mniej niż `k` pozycji akceptowanych. Masek z dokładnie `t`
pozycjami akceptowanymi jest `choose n t * q ^ t * (2 ^ b - q) ^ (n - t)`. -/
private theorem Selection.card_pattern_count_lt (n k q b : Nat) (hq : q ≤ 2 ^ b) :
    ((Finset.univ.filter fun m : Vector (Fin (2 ^ b)) n =>
      (pattern q b m).count true < k).card : Rat) = failureRate n k q b * (2 ^ b) ^ n := by
  rw [card_pattern_count_lt_nat n k q b hq]
  unfold failureRate
  have hpos : ((2 : Rat) ^ b) ^ n ≠ 0 := by positivity
  exact (div_mul_cancel₀ _ hpos).symm

/-- Porażka zachodzi dokładnie wtedy, gdy maska ma mniej niż `k` pozycji akceptowanych,
więc jej prawdopodobieństwo to wartość dystrybuanty rozkładu dwumianowego w `k - 1`. -/
theorem Selection.encode_pmf_none :
    σ.encode_pmf q b hq none = ENNReal.ofReal (failureRate n k q b) := by
  rw [Selection.encode_pmf_apply]
  have hfilter : ∀ x : Vector (Fin q) k,
      (Finset.univ.filter fun m : Vector (Fin (2 ^ b)) n => none = σ.encode q b hq x m) =
        Finset.univ.filter fun m : Vector (Fin (2 ^ b)) n =>
          (pattern q b m).count true < k := by
    intro x
    apply Finset.filter_congr
    intro m _
    exact eq_comm.trans (σ.encode_eq_none_iff q b hq x m)
  simp only [hfilter, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    card_vector_fin_cast q k, card_vector_pow_cast b n]
  have hcard := card_pattern_count_lt n k q b hq
  have h2 : ENNReal.ofReal (failureRate n k q b) =
      ((Finset.univ.filter fun m : Vector (Fin (2 ^ b)) n =>
        (pattern q b m).count true < k).card : ENNReal) / ((2 : ENNReal) ^ b) ^ n := by
    have hpos : (0 : Rat) < (2 ^ b) ^ n := by positivity
    have hfr : failureRate n k q b =
        ((Finset.univ.filter fun m : Vector (Fin (2 ^ b)) n =>
          (pattern q b m).count true < k).card : Rat) / (2 ^ b) ^ n := by
      rw [hcard]
      field_simp
    rw [hfr]
    push_cast
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity)]
    simp
  rw [h2]
  exact ennreal_aux2 _ _ _ (natCast_pow_ne_zero q k) (natCast_pow_ne_top q k)

/-- Każdy ciąg `y` z co najmniej `k` pozycjami akceptowanymi jest wynikiem z tym samym
prawdopodobieństwem `1 / (2 ^ b) ^ n`, a pozostałe ciągi nigdy się nie pojawiają. -/
theorem Selection.encode_pmf_some (y : Vector (Fin (2 ^ b)) n) :
    σ.encode_pmf q b hq (some y) =
      if (pattern q b y).count true < k
      then 0
      else (1 : ENNReal) / (2 ^ b) ^ n := by
  by_cases hlt : (pattern q b y).count true < k
  · rw [Selection.encode_pmf_apply, if_pos hlt]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hempty : (Finset.univ.filter fun m : Vector (Fin (2 ^ b)) n =>
        some y = σ.encode q b hq x m) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro m _ h
      exact absurd (σ.count_of_encode_eq_some q b hq h.symm) (not_le.mpr hlt)
    rw [hempty]
    simp
  · obtain ⟨p, hs⟩ : ∃ p, σ.select (pattern q b y) = some p := by
      cases h : σ.select (pattern q b y) with
      | none => exact absurd ((σ.eq_none_iff _).mp h) hlt
      | some p => exact ⟨p, rfl⟩
    have hp := σ.injective _ _ hs
    have hacc := σ.accepted _ _ hs
    have hy : ∀ j, (y.get (p j)).val < q := fun j => lt_of_pattern_get q b (hacc j)
    have hcard : (Finset.univ.filter fun m : Vector (Fin (2 ^ b)) n =>
        some y = σ.encode q b hq (readOut q b p y) m).card = q ^ k := by
      have h : (Finset.univ : Finset (Vector (Fin q) k)).card =
          (Finset.univ.filter fun m : Vector (Fin (2 ^ b)) n =>
            some y = σ.encode q b hq (readOut q b p y) m).card := by
        apply Finset.card_nbij' (fun e => embed q b hq p e y) (fun m => readOut q b p m)
        · intro e _
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          have hpat := pattern_embed q b hq p hp e y hacc
          have hsel : σ.select (pattern q b (embed q b hq p e y)) = some p := by
            rw [hpat]
            exact hs
          rw [σ.encode_eq_some q b hq _ _ p hsel, embed_embed q b hq p hp,
            embed_self q b hq p hp y hy]
        · intro m _
          simp
        · intro e _
          change readOut q b p (embed q b hq p e y) = e
          apply vector_ext_get
          intro j
          apply Fin.ext
          rw [readOut_get, embed_get_of_mem q b hq p hp e y j]
          exact Nat.mod_eq_of_lt (e.get j).isLt
        · intro m hm
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hm
          change embed q b hq p (readOut q b p m) y = m
          obtain ⟨hsm, hym⟩ := σ.encode_eq_some_unique q b hq hs hm.symm
          have hacc_m : ∀ j, (m.get (p j)).val < q :=
            fun j => lt_of_pattern_get q b (σ.accepted _ _ hsm j)
          apply vector_ext_get
          intro i
          by_cases hex : ∃ j, p j = i
          · obtain ⟨j, rfl⟩ := hex
            rw [embed_get_of_mem q b hq p hp]
            apply Fin.ext
            change ((readOut q b p m).get j).val = (m.get (p j)).val
            rw [readOut_get]
            exact Nat.mod_eq_of_lt (hacc_m j)
          · push Not at hex
            rw [embed_get_of_notMem q b hq p _ _ i hex]
            have key : ∀ (d : Vector (Fin q) k) (m' : Vector (Fin (2 ^ b)) n),
                (embed q b hq p d m').get i = m'.get i :=
              fun d m' => embed_get_of_notMem q b hq p d m' i hex
            rw [hym, key]
      rw [← h, Finset.card_univ, card_vector (Fin q) k, Fintype.card_fin]
    rw [Selection.encode_pmf_apply, if_neg hlt, Finset.sum_eq_single (readOut q b p y)]
    · rw [hcard, card_vector_fin_cast q k, card_vector_pow_cast b n, Nat.cast_pow]
      exact ennreal_aux1 _ _ (natCast_pow_ne_zero q k) (natCast_pow_ne_top q k)
    · intro x _ hx
      have hempty : (Finset.univ.filter fun m : Vector (Fin (2 ^ b)) n =>
          some y = σ.encode q b hq x m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro m _ h
        exact hx (σ.eq_readOut_of_encode q b hq hs h.symm)
      rw [hempty]
      simp
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem Selection.encode_pmf_eq :
    ↑(σ.encode_pmf q b hq) =
      fun
      | none =>
        ENNReal.ofReal (failureRate n k q b)
      | some y =>
        if (pattern q b y).count true < k
        then 0
        else (1 : ENNReal) / (2 ^ b) ^ n
    := by
  ext y
  cases y with | none | some y
  · simp only
    exact encode_pmf_none σ q b hq
  · simp only
    exact encode_pmf_some σ q b hq y

end InvRejSampling
