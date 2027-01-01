module

public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! # Invariant inner products on external tensor products

## References

- Related invariant inner products on tensor products and inductions:
Carmon2023, §3.1,
  Propositions 3.2–3.4; Theorem 3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped TensorProduct

variable {G H V W : Type*} [Group G] [Group H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (ρ : Representation ℂ G V) (τ : Representation ℂ H W)

/-- The external tensor product of unitary representations preserves the tensor inner product. -/
theorem externalTensor_inner
    (hρ : ∀ a : G, ∀ v w : V, inner ℂ (ρ a v) (ρ a w) = inner ℂ v w)
    (hτ : ∀ a : H, ∀ v w : W, inner ℂ (τ a v) (τ a w) = inner ℂ v w)
    (a : G × H) (v w : V ⊗[ℂ] W) :
    inner ℂ (externalTensor ρ τ a v) (externalTensor ρ τ a w) = inner ℂ v w := by
  induction v using TensorProduct.inductionOn with
  | tmul v z =>
    induction w using TensorProduct.inductionOn with
    | tmul w t =>
      change inner ℂ (ρ a.1 v ⊗ₜ[ℂ] τ a.2 z) (ρ a.1 w ⊗ₜ[ℂ] τ a.2 t) = _
      simp only [TensorProduct.inner_tmul, hρ, hτ]
    | add w t hw ht => simp only [map_add, inner_add_right, hw, ht]
  | add v z hv hz => simp only [map_add, inner_add_left, hv, hz]

end FiniteGeneralLinear
