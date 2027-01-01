module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.TwoBlocks

/-! # Identifying positive two-block coordinates with a composition

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

namespace FiniteGeneralLinear.BlockDecomposition

variable {a b n : ℕ}

/-- The positive composition with its two prescribed blocks. -/
abbrev twoComposition (ha : 0 < a) (hb : 0 < b) (h : a + b = n) : Composition n where
  blocks := [a, b]
  blocks_pos := by simpa using And.intro ha hb
  blocks_sum := by simpa using h

/-- Coordinate equivalences with equal block sizes and equal transported values are
heterogeneously equal. -/
private theorem coordinates_heq {ι α : Type*} {s t : ι → ℕ} (h : s = t)
    (e : (Σ i, Fin (s i)) ≃ α) (f : (Σ i, Fin (t i)) ≃ α)
    (he : ∀ i x, e ⟨i, x⟩ = f ⟨i, Fin.cast (congrFun h i) x⟩) : HEq e f := by
  subst t
  apply heq_of_eq
  ext ⟨i, x⟩
  exact he i x

/-- The consecutive two-block decomposition is the corresponding positive composition. -/
theorem ofComposition_twoComposition (ha : 0 < a) (hb : 0 < b) (h : a + b = n) :
    ofComposition (twoComposition ha hb h) =
      two (finSumFinEquiv.trans (finCongr h)) := by
  have hs : (twoComposition ha hb h).blocksFun = twoSizes a b := by
    funext i
    fin_cases i <;> rfl
  unfold ofComposition two
  congr 1
  apply coordinates_heq hs
  intro i x
  fin_cases i <;> apply Fin.ext
  · change 0 + x.val = x.val
    exact Nat.zero_add _
  · rfl

end FiniteGeneralLinear.BlockDecomposition
