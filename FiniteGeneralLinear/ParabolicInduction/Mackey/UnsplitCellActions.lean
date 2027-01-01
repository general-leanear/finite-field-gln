module

public import FiniteGeneralLinear.ParabolicInduction.Mackey.UnsplitRows

/-!
# Recovering unsplit row actions from the common cell projection

When each row has one nonempty cell, the cell-group identification recovers
the row Levi action of every element of the Bruhat intersection, not only
the diagonal-cell section. This compares the original cuspidal block
actions with their actions on the geometric intersection layers.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.ParameterMatrix

variable {F : Type*} [Field F] {n : ℕ} {μ ν : Composition n}

/-- On an unsplit row table, the full row action is determined by its
diagonal cell actions, including the empty cells. -/
theorem rowLevi_eq_cellProjection_of_unsplit
    (A : ParameterMatrix μ ν) (hA : ∀ i, ∃! j, 0 < A i j)
    (g : A.intersection (F := F)) :
    A.rowLevi g = A.rowGroupEquivOfUnsplit hA (A.cellProjection g) := by
  funext i
  have h := (A.rowDecomposition i).embedding_projection
    (le_of_eq ((A.rowDecomposition i).active_card_eq_one_iff.mpr (hA i)))
    (A.rowQuotient g i)
  have hp := congrFun (A.rowQuotient_projection g) i
  change (A.rowDecomposition i).projection (A.rowQuotient g i) = A.cellProjection g i at hp
  rw [hp] at h
  exact h.symm

end FiniteGeneralLinear.ParameterMatrix
