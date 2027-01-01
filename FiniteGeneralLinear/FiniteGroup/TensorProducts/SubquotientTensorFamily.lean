module

public import FiniteGeneralLinear.FiniteGroup.Constituents.Subquotients
public import FiniteGeneralLinear.FiniteGroup.Constituents.SubrepresentationFunctors

/-!
# Subquotients and external tensor families

Over a field, tensoring a family of surjective intertwiners remains
surjective. Together with the existing preservation of embeddings, this
shows that external tensor families preserve subquotients, without assuming
that representations are semisimple.
-/

@[expose] public section

noncomputable section
namespace FiniteGeneralLinear
open scoped TensorProduct
variable {k : Type*} [Field k]

/-- The external tensor map of surjective intertwiners is surjective. -/
theorem externalTensorFamilyMap_surjective {I : Type*} {G V W : I → Type*}
    [∀ i, Group (G i)] [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    {ρ : ∀ i, Representation k (G i) (V i)} {σ : ∀ i, Representation k (G i) (W i)}
    (A : ∀ i, (ρ i).IntertwiningMap (σ i)) (hA : ∀ i, Function.Surjective (A i)) :
    Function.Surjective (externalTensorFamilyMap A) := by
  classical
  choose B hB using fun i => (A i).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (hA i))
  have hcomp : (PiTensorProduct.map (fun i => (A i).toLinearMap)).comp
      (PiTensorProduct.map B) = LinearMap.id := by
    rw [← PiTensorProduct.map_comp]
    simp only [hB, PiTensorProduct.map_id]
  intro x
  refine ⟨PiTensorProduct.map B x, ?_⟩
  exact congrArg (fun f => f x) hcomp

/-- Taking an external tensor family preserves subquotient occurrence. -/
theorem IsSubquotient.externalTensorFamily {I : Type*} {G V W : I → Type*}
    [∀ i, Group (G i)] [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    {ρ : ∀ i, Representation k (G i) (V i)} {σ : ∀ i, Representation k (G i) (W i)}
    (h : ∀ i, IsSubquotient (ρ i) (σ i)) :
    IsSubquotient (externalTensorFamily ρ) (externalTensorFamily σ) := by
  classical
  choose S A hA using h
  have hincl : IsSubrepresentation (FiniteGeneralLinear.externalTensorFamily
      (fun i => (S i).toRepresentation)) (FiniteGeneralLinear.externalTensorFamily σ) :=
    IsSubrepresentation.externalTensorFamily (fun i =>
      ⟨subrepresentationInclusion (S i), Subtype.val_injective⟩)
  exact (IsSubquotient.of_surjective (externalTensorFamilyMap A)
    (externalTensorFamilyMap_surjective A hA)).trans hincl.isSubquotient

end FiniteGeneralLinear
