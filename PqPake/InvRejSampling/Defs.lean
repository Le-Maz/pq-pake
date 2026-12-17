namespace InvRejSampling

/-- Selekcja pozycji na dane dla ustalonych `n` i `k`. -/
structure Selection (n k : Nat) where
  /-- Wybrane pozycje albo `none`, gdy nie da się wybrać `k` pozycji. -/
  select : Vector Bool n → Option (Fin k → Fin n)
  /-- Wybrane pozycje są parami różne. -/
  injective : ∀ α p, select α = some p → Function.Injective p
  /-- Każda wybrana pozycja jest akceptowana we wzorcu. -/
  accepted : ∀ α p, select α = some p → ∀ j, α.get (p j) = true
  /-- Porażka dokładnie wtedy, gdy akceptowanych pozycji jest mniej niż `k`. -/
  eq_none_iff : ∀ α, select α = none ↔ α.count true < k

variable (q b : Nat) (hq : q ≤ 2 ^ b)

/-- Wzorzec akceptacji: pozycja jest akceptowana, gdy jej wartość jest mniejsza od `q`. -/
def pattern {n : Nat} (x : Vector (Fin (2 ^ b)) n) : Vector Bool n :=
  Vector.ofFn fun i => decide ((x.get i).val < q)

theorem pattern_get {n : Nat} (x : Vector (Fin (2 ^ b)) n) (i : Fin n) :
    (pattern q b x).get i = decide ((x.get i).val < q) := by
  simp [pattern, Vector.get]

variable {n k : Nat} (σ : Selection n k)

/-- Osadza dane `d` w masce `m` na pozycjach wskazanych przez selekcję.
Zwraca `none`, gdy w masce jest mniej niż `k` pozycji akceptowanych. -/
def Selection.encode
    (d : Vector (Fin q) k) (m : Vector (Fin (2 ^ b)) n) : Option (Vector (Fin (2 ^ b)) n) :=
  match σ.select (pattern q b m) with
  | none => none
  | some p =>
    some <| (List.finRange k).foldl
      (fun acc j => acc.set (p j).val (Fin.castLE hq (d.get j)) (p j).isLt) m

/-- Odczytuje dane z ciągu `y` na pozycjach wskazanych przez selekcję.
Zwraca `none`, gdy w `y` jest mniej niż `k` pozycji akceptowanych. -/
def Selection.decode
    (y : Vector (Fin (2 ^ b)) n) : Option (Fin k → Fin q) :=
  match h : σ.select (pattern q b y) with
  | none => none
  | some p =>
    some fun j =>
      ⟨(y.get (p j)).val, by
        have hacc := σ.accepted _ _ h j
        rw [pattern_get] at hacc
        simpa using hacc⟩

end InvRejSampling
