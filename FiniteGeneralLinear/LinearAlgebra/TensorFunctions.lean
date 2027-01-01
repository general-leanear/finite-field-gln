module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Flat.Basic

/-! # Tensor products of finite function spaces

## References

- Related tensor-product realization in Carmon2023, Chapter 3,
Proposition 3.2; Math738Lectures,
  Chapter 4, “Parabolic induction.”
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped TensorProduct

variable (k I J V W : Type*) [Field k] [Fintype I] [Fintype J]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

open Classical in
/-- The canonical pointwise tensor map for two finite function spaces. -/
def tensorFunctionsEquiv : (I → V) ⊗[k] (J → W) ≃ₗ[k] (I × J → V ⊗[k] W) :=
  (TensorProduct.piLeft k (J → W) (fun _ : I => V)).trans
    ((LinearEquiv.piCongrRight (fun _ : I => TensorProduct.piRight k k V (fun _ : J => W))).trans
      { toFun := fun f ij => f ij.1 ij.2
        invFun := fun f i j => f (i, j)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })

/-- The tensor-function equivalence evaluates a pure tensor pointwise on the product index set. -/
@[simp] theorem tensorFunctionsEquiv_tmul (f : I → V) (g : J → W) (i : I) (j : J) :
    tensorFunctionsEquiv k I J V W (f ⊗ₜ[k] g) (i, j) = f i ⊗ₜ[k] g j := rfl

end FiniteGeneralLinear
