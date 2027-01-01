module

public import FiniteGeneralLinear.ParabolicInduction.Mackey.MackeyJacquet
public import FiniteGeneralLinear.FiniteGroup.Constituents.Multiplicity
public import FiniteGeneralLinear.FiniteGroup.TensorFamilies.TensorFamilyIrreducibles

/-!
# Multiplicities on the diagonal-cell Levi

The parabolic intertwining dimension is a finite sum over parameter matrices
and irreducible characters of their common cell Levi. `TabularFormula` completes
the translation to Theorem 3.15 by factoring the two Jacquet multiplicities
over the individual rows and columns.

## References

- Carmon2023, Theorems 3.15 and 3.18 (tabular multiplicity and
cuspidal intertwiners);
  Math738Lectures, Chapter 4, sections on parabolic induction and cuspidal representations.
-/

@[expose] public section

namespace FiniteGeneralLinear

open scoped BigOperators

variable {F k V W : Type*} [Field F] [Finite F] [Field k] [CharZero k] [IsAlgClosed k]
  [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Module.Finite k W] {n : ℕ}

/-- The cell-Levi form of the tabular multiplicity formula. -/
theorem parabolic_cell_multiplicity (μ ν : Composition n)
    (ρ : Representation k (LeviGroup (F := F) ν) V)
    (τ : Representation k (LeviGroup (F := F) μ) W) :
    Module.finrank k ((parabolicInduction ν ρ).IntertwiningMap (parabolicInduction μ τ)) =
      ∑ A : ParameterMatrix μ ν,
        ∑ χ : IrreducibleCharacter k
            (∀ i : Fin μ.length, ∀ j : Fin ν.length, GeneralLinear (A i j) F),
          multiplicity χ (A.columnCellJacquet ρ) * multiplicity χ (A.rowCellJacquet τ) := by
  rw [finrank_parabolic_intertwining_jacquet]
  apply Finset.sum_congr rfl
  intro A _
  exact finrank_intertwining_eq_sum_multiplicities _ _

/-- Reindex the cell-Levi formula by the individual irreducible representations
in the cells of the matrix, including its zero-sized cells.
-/
theorem parabolic_matrix_multiplicity (μ ν : Composition n)
    (ρ : Representation k (LeviGroup (F := F) ν) V)
    (τ : Representation k (LeviGroup (F := F) μ) W) :
    Module.finrank k ((parabolicInduction ν ρ).IntertwiningMap (parabolicInduction μ τ)) =
      ∑ A : ParameterMatrix μ ν,
        ∑ χ : ∀ i : Fin μ.length, ∀ j : Fin ν.length,
            IrreducibleCharacter k (GeneralLinear (A i j) F),
          multiplicity (IrreducibleCharacter.tensorMatrixEquiv χ) (A.columnCellJacquet ρ) *
            multiplicity (IrreducibleCharacter.tensorMatrixEquiv χ) (A.rowCellJacquet τ) := by
  classical
  rw [parabolic_cell_multiplicity]
  apply Finset.sum_congr rfl
  intro A _
  exact (Equiv.sum_comp IrreducibleCharacter.tensorMatrixEquiv _).symm

end FiniteGeneralLinear
