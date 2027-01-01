module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.FirstBlock

/-! # Composition and block coordinates of the initial-block embedding

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F : Type*} [Field F] {a b c : ℕ}

theorem firstBlockEmbedding_trans (hab : a ≤ b) (hbc : b ≤ c) (g : GeneralLinear a F) :
    firstBlockEmbedding hbc (firstBlockEmbedding hab g) =
      firstBlockEmbedding (Nat.le_trans hab hbc) g := by
  apply Units.ext
  ext i j
  rw [firstBlockEmbedding_entry, firstBlockEmbedding_entry]
  by_cases hij : i.val < b ∧ j.val < b
  · rw [dite_eq_left hij, firstBlockEmbedding_entry]
    by_cases hij' : i.val < a ∧ j.val < a <;>
      simp [hij', Matrix.one_apply, Fin.ext_iff]
  · have hij' : ¬ (i.val < a ∧ j.val < a) := by omega
    rw [dite_eq_right hij, dite_eq_right hij']

/-- The initial-block matrix is `diag(g,I)` in the standard sum coordinates. -/
theorem firstBlockEmbedding_sum_matrix (g : GeneralLinear a F) :
    (firstBlockEmbedding (by omega : a ≤ a + b) g).val.submatrix
      (finSumFinEquiv (m := a) (n := b)) (finSumFinEquiv (m := a) (n := b)) =
        Matrix.fromBlocks g.val 0 0 1 := by
  ext i j
  change (firstBlockEmbedding _ g).val (finSumFinEquiv i) (finSumFinEquiv j) = _
  rw [firstBlockEmbedding_entry]
  cases i with
  | inl i => cases j with
    | inl j => simp [i.isLt, j.isLt]
    | inr j => simp [Matrix.one_apply, Fin.ext_iff]; omega
  | inr i => cases j with
    | inl j => simp [Matrix.one_apply, Fin.ext_iff]; omega
    | inr j => simp [Matrix.one_apply, Fin.ext_iff]

@[simp] theorem firstBlockEmbedding_castLE (h : a ≤ b) (g : GeneralLinear a F) (i j : Fin a) :
    (firstBlockEmbedding h g).val (Fin.castLE h i) (Fin.castLE h j) = g.val i j := by
  simp [firstBlockEmbedding_entry, i.isLt, j.isLt]

end FiniteGeneralLinear
