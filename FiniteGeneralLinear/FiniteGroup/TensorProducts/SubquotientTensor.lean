module

public import FiniteGeneralLinear.FiniteGroup.Constituents.Subquotients
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorIntertwiners
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Subquotients and binary external tensor products

Over a field, tensoring an equivariant embedding remains injective and
tensoring surjections remains surjective. Thus a binary external tensor
product preserves subquotient occurrences in arbitrary characteristic.
-/

@[expose] public section

noncomputable section
namespace FiniteGeneralLinear
open scoped TensorProduct

variable {k G H U V U' V' : Type*} [Field k] [Group G] [Group H]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup U'] [Module k U'] [AddCommGroup V'] [Module k V']

/-- External tensor products preserve embeddings in both factors. -/
theorem IsSubrepresentation.externalTensor
    {ρ : Representation k G U} {σ : Representation k G U'}
    {τ : Representation k H V} {ω : Representation k H V'}
    (hρ : IsSubrepresentation ρ σ) (hτ : IsSubrepresentation τ ω) :
    IsSubrepresentation (FiniteGeneralLinear.externalTensor ρ τ)
      (FiniteGeneralLinear.externalTensor σ ω) := by
  obtain ⟨A, hA⟩ := hρ
  obtain ⟨B, hB⟩ := hτ
  refine ⟨externalTensorMap A B, ?_⟩
  change Function.Injective (TensorProduct.map A.toLinearMap B.toLinearMap)
  exact TensorProduct.map_injective_of_flat_flat _ _ hA hB

/-- External tensor products preserve subquotient occurrence in both factors. -/
theorem IsSubquotient.externalTensor
    {ρ : Representation k G U} {σ : Representation k G U'}
    {τ : Representation k H V} {ω : Representation k H V'}
    (hρ : IsSubquotient ρ σ) (hτ : IsSubquotient τ ω) :
    IsSubquotient (FiniteGeneralLinear.externalTensor ρ τ)
      (FiniteGeneralLinear.externalTensor σ ω) := by
  obtain ⟨S, A, hA⟩ := hρ
  obtain ⟨T, B, hB⟩ := hτ
  let i := externalTensorMap (subrepresentationInclusion S) (subrepresentationInclusion T)
  have hi : Function.Injective i := by
    change Function.Injective (TensorProduct.map S.toSubmodule.subtype T.toSubmodule.subtype)
    exact TensorProduct.map_injective_of_flat_flat _ _ Subtype.val_injective Subtype.val_injective
  let q := externalTensorMap A B
  have hq : Function.Surjective q := by
    change Function.Surjective (TensorProduct.map A.toLinearMap B.toLinearMap)
    exact TensorProduct.map_surjective hA hB
  exact (IsSubquotient.of_surjective q hq).trans ⟨i.range,
    (intertwinerRangeEquiv i hi).symm.toIntertwiningMap,
    (intertwinerRangeEquiv i hi).symm.surjective⟩

end FiniteGeneralLinear
