module

public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorProduct
public import Mathlib.LinearAlgebra.PiTensorProduct.Generators

/-!
# Splitting an external tensor family

The tensor representation of a product can be split into one chosen factor
and the tensor representation of the remaining factors. This is a direct
equivalence of representations, valid in arbitrary characteristic and
without finite-group or semisimplicity assumptions.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped TensorProduct

variable {k I : Type*} [CommRing k] [DecidableEq I]
  {G V : I → Type*} [∀ i, Group (G i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- Separate a chosen component from a dependent product of groups. -/
def piTailHeadGroup (i₀ : I) :
    (∀ i, G i) ≃* ((∀ i : ({i₀}ᶜ : Set I), G i) × G i₀) where
  toEquiv := (Equiv.piSplitAt i₀ G).trans (Equiv.prodComm _ _)
  map_mul' _ _ := rfl

/-- Splitting the group and tensor family gives the binary external tensor
product of the remaining factors with the selected factor. -/
def externalTensorFamilySplitEquiv (ρ : ∀ i, Representation k (G i) (V i)) (i₀ : I) :
    (externalTensorFamily ρ).Equiv
      ((externalTensor (externalTensorFamily (fun i : ({i₀}ᶜ : Set I) => ρ i)) (ρ i₀)).comp
        (piTailHeadGroup (G := G) i₀).toMonoidHom) := by
  refine Representation.Equiv.mk (PiTensorProduct.equivPiTensorComplSingletonTensor k V i₀) ?_
  intro g
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  change PiTensorProduct.equivPiTensorComplSingletonTensor k V i₀
      (PiTensorProduct.map (fun i => ρ i (g i)) (PiTensorProduct.tprod k x)) =
    TensorProduct.map (PiTensorProduct.map (fun i : ({i₀}ᶜ : Set I) => ρ i (g i)))
      (ρ i₀ (g i₀)) (PiTensorProduct.equivPiTensorComplSingletonTensor k V i₀
        (PiTensorProduct.tprod k x))
  simp
  rfl

end FiniteGeneralLinear
