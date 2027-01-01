module

public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorProduct
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! # Products of two linear functionals

## References

- Related tensor-product functionals: Carmon2023, §3.1, Propositions
3.2–3.4; Theorem 3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped TensorProduct

variable {k G H V W : Type*} [Field k] [Group G] [Group H]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The functional on a binary tensor product sending a pure tensor to the product of the two
functional values. -/
def tensorFunctional (φ : Module.Dual k V) (η : Module.Dual k W) :
    Module.Dual k (V ⊗[k] W) :=
  TensorProduct.lift (φ.smulRight η)

@[simp] theorem tensorFunctional_tmul (φ : Module.Dual k V) (η : Module.Dual k W)
    (v : V) (w : W) : tensorFunctional φ η (v ⊗ₜ[k] w) = φ v * η w := rfl

theorem tensorFunctional_externalTensor
    (ρ : Representation k G V) (σ : Representation k H W)
    (φ : Module.Dual k V) (η : Module.Dual k W) (g : G) (h : H) (s t : k)
    (hφ : ∀ v, φ (ρ g v) = s * φ v)
    (hη : ∀ w, η (σ h w) = t * η w) (z : V ⊗[k] W) :
    tensorFunctional φ η (externalTensor ρ σ (g, h) z) =
      (s * t) * tensorFunctional φ η z := by
  induction z using TensorProduct.inductionOn with
  | tmul v w =>
    change φ (ρ g v) * η (σ h w) = _
    rw [hφ, hη, tensorFunctional_tmul]
    ring
  | add x y hx hy =>
    simp only [map_add, hx, hy, mul_add]

end FiniteGeneralLinear
