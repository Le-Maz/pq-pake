import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Fin
set_option linter.style.header false

namespace VectorFinSplit

section ListHelpers

/-- Separates a list of sums into side tags, the left values and the right values. -/
private def splitList {α β : Type u} : List (α ⊕ β) → List Bool × List α × List β
  | [] => ([], [], [])
  | .inl x :: rest =>
    let (isLeft, lefts, rights) := splitList rest
    (true :: isLeft, x :: lefts, rights)
  | .inr y :: rest =>
    let (isLeft, lefts, rights) := splitList rest
    (false :: isLeft, lefts, y :: rights)

/-- Merges side tags with left and right values back into a list of sums. -/
private def mergeList {α β : Type u} :
    List Bool → List α → List β → List (α ⊕ β)
  | true :: isLeft, x :: lefts, rights => .inl x :: mergeList isLeft lefts rights
  | false :: isLeft, lefts, y :: rights => .inr y :: mergeList isLeft lefts rights
  | _, _, _ => []

private theorem mergeList_splitList {α β : Type u} (l : List (α ⊕ β)) :
    mergeList (splitList l).1 (splitList l).2.1 (splitList l).2.2 = l := by
  induction l with
  | nil => rfl
  | cons head tail ih =>
    rcases hr : splitList tail with ⟨isLeft, lefts, rights⟩
    rw [hr] at ih
    cases head <;> simp_all [splitList, mergeList]

private theorem splitList_mergeList {α β : Type u}
    {isLeft : List Bool} {lefts : List α} {rights : List β}
    (hl : lefts.length = isLeft.count true) (hr : rights.length = isLeft.count false) :
    splitList (mergeList isLeft lefts rights) = (isLeft, lefts, rights) := by
  induction isLeft generalizing lefts rights with
  | nil =>
    obtain rfl : lefts = [] := by simpa using hl
    obtain rfl : rights = [] := by simpa using hr
    rfl
  | cons h t ih =>
    cases h with
    | true =>
      cases lefts with
      | nil => simp at hl
      | cons x lefts =>
        have hl' : lefts.length = t.count true := by simpa using hl
        have hr' : rights.length = t.count false := by simpa using hr
        simp [mergeList, splitList, ih hl' hr']
    | false =>
      cases rights with
      | nil => simp at hr
      | cons y rights =>
        have hl' : lefts.length = t.count true := by simpa using hl
        have hr' : rights.length = t.count false := by simpa using hr
        simp [mergeList, splitList, ih hl' hr']

private theorem splitList_lengths {α β : Type u} (l : List (α ⊕ β)) :
    let ⟨isLeft, lefts, rights⟩ := splitList l
    isLeft.length = l.length ∧
    lefts.length = isLeft.count true ∧
    rights.length = isLeft.count false := by
  induction l with
  | nil => simp [splitList]
  | cons head tail ih =>
    rcases hr : splitList tail with ⟨isLeft, lefts, rights⟩
    rw [hr] at ih
    cases head <;> simp_all [splitList]

private theorem mergeList_length {α β : Type u}
    {isLeft : List Bool} {lefts : List α} {rights : List β}
    (hl : lefts.length = isLeft.count true) (hr : rights.length = isLeft.count false) :
    (mergeList isLeft lefts rights).length = isLeft.length := by
  have key := splitList_mergeList hl hr
  have h := (splitList_lengths (mergeList isLeft lefts rights)).1
  rw [key] at h
  simpa using h.symm

end ListHelpers

section VectorHelpers

private theorem count_toList {n : Nat} (v : Vector Bool n) (x : Bool) :
    v.toList.count x = v.count x :=
  Vector.count_toList

private theorem sigma_eq_of_toArray_eq {α β : Type u} {n : Nat}
    {w v : Vector Bool n}
    {lefts : Vector α (w.count true)} {rights : Vector β (w.count false)}
    {lefts' : Vector α (v.count true)} {rights' : Vector β (v.count false)}
    (hw : w = v) (hl : lefts.toArray = lefts'.toArray) (hr : rights.toArray = rights'.toArray) :
    letI T := (v : Vector Bool n) × Vector α (v.count true) × Vector β (v.count false)
    (⟨w, lefts, rights⟩ : T) = ⟨v, lefts', rights'⟩ := by
  subst hw
  obtain rfl := Vector.toArray_inj.mp hl
  obtain rfl := Vector.toArray_inj.mp hr
  rfl

/-- A vector of sums is a tag vector together with vectors of the left and right values. -/
private def splitVector (α β : Type u) (n : Nat) :
    Vector (α ⊕ β) n ≃
      (isLeft : Vector Bool n) × Vector α (isLeft.count true) × Vector β (isLeft.count false) where
  toFun x := by
    have h := splitList_lengths x.toList
    rcases hl : splitList x.toList with ⟨isLeft, lefts, rights⟩
    simp only [hl] at h
    exact ⟨⟨isLeft.toArray, by simp [h.1]⟩,
      ⟨lefts.toArray, by simp [Vector.count, h.2.1]⟩,
      ⟨rights.toArray, by simp [Vector.count, h.2.2]⟩⟩
  invFun y := by
    obtain ⟨isLeft, lefts, rights⟩ := y
    refine ⟨(mergeList isLeft.toList lefts.toList rights.toList).toArray, ?_⟩
    simpa using mergeList_length
      (by simp : lefts.toList.length = isLeft.toList.count true)
      (by simp : rights.toList.length = isLeft.toList.count false)
  left_inv x := by
    apply Vector.toArray_inj.mp
    simp [mergeList_splitList, Vector.toList]
  right_inv y := by
    obtain ⟨isLeft, lefts, rights⟩ := y
    have hl : lefts.toList.length = isLeft.toList.count true := by simp
    have hr : rights.toList.length = isLeft.toList.count false := by simp
    have key := splitList_mergeList hl hr
    refine sigma_eq_of_toArray_eq ?_ ?_ ?_
    <;> simp [key]
    <;> rfl

/-- Bit vectors of length `n` correspond to subsets of `Fin n`. -/
private def vectorBoolEquivFinset (n : Nat) : Vector Bool n ≃ Finset (Fin n) where
  toFun v := Finset.univ.filter fun i => v[i] = true
  invFun I := Vector.ofFn fun i => decide (i ∈ I)
  left_inv v := by ext i; simp
  right_inv I := by ext i; simp

/-- Grouping a sigma type by the value of a function into `Fin (n + 1)`. -/
private def sigmaFiberEquivG {X : Type*} {n : Nat} (f : X → Fin (n + 1)) (G : Nat → Type*) :
    (x : X) × G (f x) ≃ (k : Fin (n + 1)) × { x : X // f x = k } × G k where
  toFun p := ⟨f p.1, ⟨p.1, rfl⟩, p.2⟩
  invFun q := ⟨q.2.1.1, cast (congrArg (fun j : Fin (n + 1) => G j) q.2.1.2.symm) q.2.2⟩
  left_inv p := by
    rcases p with ⟨x, g⟩
    rfl
  right_inv q := by
    rcases q with ⟨k, ⟨x, rfl⟩, g⟩
    rfl

/-- Vectors of equal lengths are equivalent. -/
private def vectorCongrLength {α : Type u} {a b : Nat} (h : a = b) : Vector α a ≃ Vector α b where
  toFun := Vector.cast h
  invFun := Vector.cast h.symm
  left_inv v := by subst h; rfl
  right_inv v := by subst h; rfl

/-- Vectors of equivalent items are equivalent. -/
private def vectorCongrItem {α β : Type u} {n : Nat} (h : α ≃ β) : Vector α n ≃ Vector β n where
  toFun x := x.map h
  invFun y := y.map h.symm
  left_inv x := by
    ext i hi
    simp
  right_inv y := by
    ext i hi
    simp

private theorem count_false_eq {n : Nat} (v : Vector Bool n) :
    v.count false + v.count true = n := by
  induction n with
  | zero =>
    simp [v.eq_empty_of_size_eq_zero]
  | succ n ih =>
    let ih' := ih v.pop
    rw [← v.push_pop_back]
    simp [Vector.count_push]
    by_cases h : v.back
    all_goals
    simp [h]
    omega

/-- The number of `true` entries of a bit vector as an element of `Fin (n + 1)`. -/
private def countFin {n : Nat} (v : Vector Bool n) : Fin (n + 1) :=
  ⟨v.count true, by have := count_false_eq v; omega⟩

private theorem countFin_val {n : Nat} (v : Vector Bool n) :
    (countFin v : Nat) = v.count true := rfl

/-- The number of `true` entries of a bit vector as a sum of indicators over its indices. -/
private theorem count_true_eq_sum {n : Nat} (v : Vector Bool n) :
    v.count true = ∑ i : Fin n, if v[(i : Nat)] = true then 1 else 0 := by
  induction n with
  | zero =>
    simp [v.eq_empty_of_size_eq_zero]
  | succ n ih =>
    rw [← v.push_pop_back, Fin.sum_univ_castSucc]
    simp [Vector.count_push, ih v.pop]

/--
The subset corresponding to a bit vector has as
many elements as the vector has `true` entries.
-/
private theorem card_vectorBoolEquivFinset {n : Nat} (v : Vector Bool n) :
    (vectorBoolEquivFinset n v).card = v.count true := by
  simp only [vectorBoolEquivFinset, Fin.getElem_fin, Equiv.coe_fn_mk]
  rw [Finset.card_filter]
  exact (count_true_eq_sum v).symm

/-- Regroups the tag vector by its number of `true` entries, turning it into a subset of `Fin n`. -/
private def splitEquivFinsetCard (α β : Type u) (n : Nat) :
    (isLeft : Vector Bool n) × Vector α (isLeft.count true) × Vector β (isLeft.count false) ≃
      (k : Fin (n + 1)) × { I : Finset (Fin n) // I.card = k } × Vector α k × Vector β (n - k) :=
  let G : Nat → Type u := fun j => Vector α j × Vector β (n - j)
  let T := (isLeft : Vector Bool n) × Vector α (isLeft.count true) × Vector β (isLeft.count false)
  let e₁ : T ≃ (v : Vector Bool n) × G (countFin v) :=
    Equiv.sigmaCongrRight fun v =>
      Equiv.prodCongr (Equiv.refl _)
        (vectorCongrLength (by have := count_false_eq v; rw [countFin_val]; omega))
  let e₂ := sigmaFiberEquivG countFin G
  let e₃ : ((k : Fin (n + 1)) × { v : Vector Bool n // countFin v = k } × G k) ≃
      ((k : Fin (n + 1)) × { I : Finset (Fin n) // I.card = k } × Vector α k × Vector β (n - k)) :=
    Equiv.sigmaCongrRight fun k =>
      Equiv.prodCongr
        (Equiv.subtypeEquiv (vectorBoolEquivFinset n) fun v => by
          simp [countFin, card_vectorBoolEquivFinset, Fin.ext_iff])
        (Equiv.refl _)
  e₁.trans (e₂.trans e₃)

/--
A vector of sums of length `n` is a number `k`, a subset of `Fin n` of size `k`
(the positions of the left values), a vector of `k` left values and a vector of
`n - k` right values.
-/
private def vectorSumEquivFinsetCard (α β : Type u) (n : Nat) :
    Vector (α ⊕ β) n ≃
      (k : Fin (n + 1)) × { I : Finset (Fin n) // I.card = k } × Vector α k × Vector β (n - k) :=
  (splitVector α β n).trans (splitEquivFinsetCard α β n)

end VectorHelpers

section FinSplit

/-- Splits `Fin q'` into `Fin q` and `Fin (q' - q)` for `q ≤ q'`. -/
private def finSplitSum {q q' : Nat} (h : q ≤ q') : Fin q' ≃ Fin q ⊕ Fin (q' - q) :=
  (finCongr (by omega : q' = q + (q' - q))).trans finSumFinEquiv.symm

private theorem finSplitSum_isLeft {q q' : Nat} (h : q ≤ q') (x : Fin q') :
    (finSplitSum h x).isLeft = decide (x.val < q) := by
  have hx' := x.isLt
  by_cases hx : x.val < q
  · have e : finSplitSum h x = Sum.inl ⟨x.val, hx⟩ := by
      simp only [finSplitSum, Equiv.trans_apply]
      rw [Equiv.symm_apply_eq]
      ext
      simp
    simp [e, hx]
  · have e : finSplitSum h x = Sum.inr ⟨x.val - q, by omega⟩ := by
      simp only [finSplitSum, Equiv.trans_apply]
      rw [Equiv.symm_apply_eq]
      ext
      simp
      omega
    simp [e, hx]

end FinSplit

end VectorFinSplit

/--
A vector over `Fin q'` of length `n`, for `q ≤ q'`, is a number `k`, a subset of `Fin n` of size `k`
(the positions with values below `q`), a vector of `k` values in `Fin q` and a vector of
`n - k` values in `Fin (q' - q)`.
-/
def VectorFinSplit (q q' n : Nat) :=
  (k : Fin (n + 1)) ×
    { I : Finset (Fin n) // I.card = k } ×
    Vector (Fin q) k ×
    Vector (Fin (q' - q)) (n - k)

namespace VectorFinSplit

def equiv {q q' n : Nat} (h : q ≤ q') :
    Vector (Fin q') n ≃ VectorFinSplit q q' n := calc
  _ ≃ Vector (Fin q ⊕ Fin (q' - q)) n := vectorCongrItem (finSplitSum h)
  _ ≃ _ := vectorSumEquivFinsetCard _ _ _

variable {q q' n : Nat} {h : q ≤ q'} (s : VectorFinSplit q q' n)

/-- Number of entries strictly less than `q`. -/
def slotCount : Fin (n + 1) :=
  s.1

/-- Positions of the entries that are strictly less than `q`. -/
def slotPositions : Finset (Fin n) :=
  s.2.1.1

/-- Proof that `slotPositions` has cardinality `slotCount`. -/
theorem slotPositions_card : s.slotPositions.card = s.slotCount :=
  s.2.1.2

/-- The entries that are strictly less than `q`, in the order they appear. -/
def slotValues : Vector (Fin q) s.slotCount :=
  s.2.2.1

/-- The entries that are at least `q`, shifted down by `q`, in the order they appear. -/
def rejValues : Vector (Fin (q' - q)) (n - s.slotCount) :=
  s.2.2.2

end VectorFinSplit
