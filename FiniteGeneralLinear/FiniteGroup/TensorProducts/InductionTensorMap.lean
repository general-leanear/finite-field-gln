module

public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorProduct
public import FiniteGeneralLinear.FiniteGroup.Induction.Induction
public import FiniteGeneralLinear.LinearAlgebra.TensorFunctions

/-! # The canonical tensor map on coinduced functions

Unlike a representation equivalence obtained from characters, this map has a
prescribed evaluation formula. It is suitable for comparing standard operators
under induction in stages.

## References

- Carmon2023, §3.1, Propositions 3.2–3.4 (tensor products and
parabolic induction); Theorem 3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped TensorProduct

variable {k G J H K V W : Type*} [Field k]
  [Group G] [Fintype G] [Group J] [Fintype J] [Group H] [Group K]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (φ : H →* G) (χ : K →* J)
  (ρ : Representation k H V) (τ : Representation k K W)

/-- Evaluate a tensor of coinduced functions as a tensor-valued function on the product group. -/
def coindTensorFunctionMap :
    Representation.coindV φ ρ ⊗[k] Representation.coindV χ τ →ₗ[k] (G × J → V ⊗[k] W) :=
  (tensorFunctionsEquiv k G J V W).toLinearMap.comp
    (TensorProduct.map (Representation.coindV φ ρ).subtype (Representation.coindV χ τ).subtype)

@[simp] theorem coindTensorFunctionMap_tmul
    (f : Representation.coindV φ ρ) (g : Representation.coindV χ τ) (x : G × J) :
    coindTensorFunctionMap φ χ ρ τ (f ⊗ₜ[k] g) x = f.val x.1 ⊗ₜ[k] g.val x.2 := rfl

theorem coindTensorFunctionMap_mem
    (z : Representation.coindV φ ρ ⊗[k] Representation.coindV χ τ) :
    coindTensorFunctionMap φ χ ρ τ z ∈
      Representation.coindV (MonoidHom.prodMap φ χ) (externalTensor ρ τ) := by
  induction z using TensorProduct.inductionOn with
  | tmul f g =>
    intro a b
    change f.val (φ a.1 * b.1) ⊗ₜ[k] g.val (χ a.2 * b.2) = _
    rw [f.property, g.property]
    rfl
  | add z t hz ht =>
    rw [map_add]
    exact Submodule.add_mem _ hz ht

/-- Pointwise tensor products give the canonical map for induction on a product. -/
def coindTensorMap :
    (externalTensor (Representation.coind φ ρ) (Representation.coind χ τ)).IntertwiningMap
      (Representation.coind (MonoidHom.prodMap φ χ) (externalTensor ρ τ)) where
  toLinearMap := (coindTensorFunctionMap φ χ ρ τ).codRestrict _
    (coindTensorFunctionMap_mem φ χ ρ τ)
  isIntertwining' a := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul f g =>
      apply Subtype.ext
      funext x
      rfl
    | add z t hz ht =>
      simp only [LinearMap.comp_apply, map_add] at hz ht ⊢
      rw [hz, ht]

@[simp] theorem coindTensorMap_tmul
    (f : Representation.coindV φ ρ) (g : Representation.coindV χ τ) (x : G × J) :
    (coindTensorMap φ χ ρ τ (f ⊗ₜ[k] g)).val x = f.val x.1 ⊗ₜ[k] g.val x.2 := rfl

theorem coindTensorMap_injective : Function.Injective (coindTensorMap φ χ ρ τ) := by
  intro z t he
  have hi := TensorProduct.map_injective_of_flat_flat
    (Representation.coindV φ ρ).subtype (Representation.coindV χ τ).subtype
    (Submodule.injective_subtype _) (Submodule.injective_subtype _)
  apply hi
  apply (tensorFunctionsEquiv k G J V W).injective
  exact congrArg Subtype.val he

end FiniteGeneralLinear
