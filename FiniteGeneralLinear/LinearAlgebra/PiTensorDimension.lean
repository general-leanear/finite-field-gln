module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Dimension of a finite tensor family

Tensoring finite bases gives a basis indexed by the product of their
index sets. Counting its elements gives the product dimension formula.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped TensorProduct

/-- The dimension of a finite tensor family is the product of its factor dimensions. -/
theorem finrank_piTensorProduct {K I : Type*} [Field K] [Fintype I]
    {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, Module.Finite K (V i)] :
    Module.finrank K (⨂[K] i, V i) = ∏ i, Module.finrank K (V i) := by
  classical
  rw [Module.finrank_eq_card_basis
    (_root_.Basis.piTensorProduct (fun i => Module.finBasis K (V i))), Fintype.card_pi]
  simp only [Fintype.card_fin]

end FiniteGeneralLinear
