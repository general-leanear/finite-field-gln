module

public import FiniteGeneralLinear.ParabolicInduction.Mackey.CellMultiplicity
public import FiniteGeneralLinear.ParabolicInduction.Mackey.ColumnParabolics

/-!
# The tabular multiplicity formula (Theorem 3.15)

The summation runs over parameter matrices and the irreducible representations
in their cells. Each summand is the product of the row and column induction
multiplicities. Summands with a zero multiplicity contribute zero, so this is
equivalent to the thesis's sum restricted to the stated occurrence conditions.
The proof works for arbitrary finite-dimensional inducing representations.
-/

@[expose] public section

namespace FiniteGeneralLinear

open scoped BigOperators

variable {F k : Type*} [Field F] [Finite F] [Field k] [CharZero k] [IsAlgClosed k]
  {n : ℕ}

/-- Theorem 3.15, with the row and column inductions formed from their actual
block decompositions, including zero-sized cells.

Reference: Carmon2023, Theorems 3.15 and 3.18 (tabular multiplicity
and cuspidal intertwiners);
Math738Lectures, Chapter 4, sections on parabolic induction and cuspidal representations.
-/
theorem parabolic_tabular_multiplicity (μ ν : Composition n)
    {V : Fin μ.length → Type*} {W : Fin ν.length → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, Module.Finite k (V i)]
    [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)] [∀ j, Module.Finite k (W j)]
    (π : ∀ i, Representation k (GeneralLinear (μ.blocksFun i) F) (V i))
    (τ : ∀ j, Representation k (GeneralLinear (ν.blocksFun j) F) (W j)) :
    Module.finrank k ((parabolicProduct μ π).IntertwiningMap (parabolicProduct ν τ)) =
      ∑ A : ParameterMatrix μ ν,
        ∑ χ : ∀ i j, IrreducibleCharacter k (GeneralLinear (A i j) F),
          (∏ i, Module.finrank k ((π i).IntertwiningMap
            ((A.rowDecomposition i).induction
              (externalTensorFamily (fun j => (χ i j).representation))))) *
          (∏ j, Module.finrank k ((τ j).IntertwiningMap
            ((A.columnDecomposition j).induction
              (externalTensorFamily (fun i => (χ i j).representation))))) := by
  rw [finrank_intertwining_comm]
  unfold parabolicProduct
  rw [parabolic_matrix_multiplicity]
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro χ _
  rw [A.row_cell_multiplicity, A.column_cell_multiplicity, Nat.mul_comm]

end FiniteGeneralLinear
