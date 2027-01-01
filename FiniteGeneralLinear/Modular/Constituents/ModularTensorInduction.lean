module

public import FiniteGeneralLinear.FiniteGroup.Induction.InductionDimension
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.InductionTensorMap
public import FiniteGeneralLinear.FiniteGroup.Induction.InductionRelabeling

/-!
# Tensor products and finite induction in arbitrary characteristic

Coset coordinates show that the canonical tensor map for induction on a
product of finite groups is an equivalence over any coefficient field. This
argument does not use characters or semisimplicity.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear
open scoped TensorProduct

variable {k G J V W : Type*} [Field k] [Group G] [Fintype G] [Group J] [Fintype J]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (H : Subgroup G) (K : Subgroup J) (ρ : Representation k H V) (τ : Representation k K W)

/-- Coset coordinates for induction from a product of subgroups. -/
def productInducedSpaceCosetEquiv :
    Representation.coindV (MonoidHom.prodMap H.subtype K.subtype) (externalTensor ρ τ) ≃ₗ[k]
      ((RightCosets H × RightCosets K) → V ⊗[k] W) where
  toFun f q := f.val (q.1.out, q.2.out)
  invFun F := ⟨fun x => (externalTensor ρ τ) (rightCosetFactor H x.1, rightCosetFactor K x.2)
      (F (rightCoset H x.1, rightCoset K x.2)), by
    intro h x
    change (externalTensor ρ τ)
        (rightCosetFactor H (h.1.val * x.1), rightCosetFactor K (h.2.val * x.2))
        (F (rightCoset H (h.1.val * x.1), rightCoset K (h.2.val * x.2))) = _
    rw [rightCoset_mul, rightCoset_mul, rightCosetFactor_mul, rightCosetFactor_mul]
    change (externalTensor ρ τ)
      ((h.1, h.2) * (rightCosetFactor H x.1, rightCosetFactor K x.2)) _ = _
    rw [map_mul, Module.End.mul_apply]⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    have hf := f.property (rightCosetFactor H x.1, rightCosetFactor K x.2)
      ((rightCoset H x.1).out, (rightCoset K x.2).out)
    have he : ((rightCosetFactor H x.1).val * (rightCoset H x.1).out,
        (rightCosetFactor K x.2).val * (rightCoset K x.2).out) = x := by
      apply Prod.ext <;> simp [rightCosetFactor, mul_assoc]
    change f.val ((rightCosetFactor H x.1).val * (rightCoset H x.1).out,
        (rightCosetFactor K x.2).val * (rightCoset K x.2).out) = _ at hf
    rw [he] at hf
    exact hf.symm
  right_inv F := by
    funext q
    change (externalTensor ρ τ) (rightCosetFactor H q.1.out, rightCosetFactor K q.2.out)
      (F (rightCoset H q.1.out, rightCoset K q.2.out)) = F q
    rw [rightCosetFactor_out, rightCosetFactor_out]
    change (externalTensor ρ τ) (1 : H × K) _ = _
    rw [map_one]
    simp only [Module.End.one_apply]
    change F (Quotient.mk'' q.1.out, Quotient.mk'' q.2.out) = F q
    simp only [Quotient.out_eq', Prod.mk.eta]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The canonical tensor map becomes the usual tensor-function equivalence
in coset coordinates. -/
theorem coindTensorMap_in_coset_coordinates
    [Fintype (RightCosets H)] [Fintype (RightCosets K)]
    (z : InducedSpace H ρ ⊗[k] InducedSpace K τ) :
    productInducedSpaceCosetEquiv H K ρ τ (coindTensorMap H.subtype K.subtype ρ τ z) =
      (tensorFunctionsEquiv k (RightCosets H) (RightCosets K) V W)
        (TensorProduct.congr (inducedSpaceCosetEquiv H ρ) (inducedSpaceCosetEquiv K τ) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul f g => rfl
  | add z t hz ht => simp only [map_add, hz, ht]

/-- The canonical external-tensor induction map is a representation
equivalence in every coefficient characteristic. -/
def modularExternalTensorInductionEquiv :
    (externalTensor (induced H ρ) (induced K τ)).Equiv
      (Representation.coind (MonoidHom.prodMap H.subtype K.subtype) (externalTensor ρ τ)) := by
  let : Fintype (RightCosets H) := Fintype.ofFinite _
  let : Fintype (RightCosets K) := Fintype.ofFinite _
  let i := coindTensorMap H.subtype K.subtype ρ τ
  have hi : Function.Injective i := coindTensorMap_injective H.subtype K.subtype ρ τ
  let e := (TensorProduct.congr (inducedSpaceCosetEquiv H ρ) (inducedSpaceCosetEquiv K τ)).trans
    (tensorFunctionsEquiv k (RightCosets H) (RightCosets K) V W)
  have hs : Function.Surjective i := by
    intro f
    refine ⟨e.symm (productInducedSpaceCosetEquiv H K ρ τ f), ?_⟩
    apply (productInducedSpaceCosetEquiv H K ρ τ).injective
    rw [coindTensorMap_in_coset_coordinates]
    exact e.apply_symm_apply _
  exact Representation.Equiv.mk (LinearEquiv.ofBijective i.toLinearMap ⟨hi, hs⟩)
    (fun g => i.isIntertwining' g)

/-- Induction from the product subgroup is the external tensor product of
the two inductions, for arbitrary inducing representations. -/
def modularProductInductionEquiv :
    (externalTensor (induced H ρ) (induced K τ)).Equiv
      (induced (H.prod K) ((externalTensor ρ τ).comp (H.prodEquiv K).toMonoidHom)) := by
  let e₁ := modularExternalTensorInductionEquiv H K ρ τ
  let e₂ := coindDomainEquiv (H.prodEquiv K) (MonoidHom.prodMap H.subtype K.subtype)
    (externalTensor ρ τ)
  have hm : (MonoidHom.prodMap H.subtype K.subtype).comp (H.prodEquiv K).toMonoidHom =
      (H.prod K).subtype := by
    apply MonoidHom.ext
    intro p
    rfl
  rw [hm] at e₂
  exact e₁.trans e₂

end FiniteGeneralLinear
