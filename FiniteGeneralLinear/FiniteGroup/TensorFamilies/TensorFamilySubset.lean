module

public import FiniteGeneralLinear.FiniteGroup.TensorFamilies.TensorFamilySplit
public import Mathlib.Logic.Equiv.Set

/-!
# Separating a subset of an external tensor family

Partitioning the indices separates the tensor family into the tensor
product of its two parts. Mathlib's reindexing and dependent sum tensor
equivalences give the linear map; its formula on pure tensors proves
equivariance. In particular, factors on which a group map acts trivially
can be separated without assuming semisimplicity.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped TensorProduct

variable {k I : Type*} [CommRing k] {G V : I → Type*}
  [∀ i, Group (G i)] [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  (p : I → Prop) [DecidablePred p]

/-- Split a dependent product of groups into a subset and its complement. -/
def piSubsetComplGroup : (∀ i, G i) ≃*
    ((∀ i : {i // p i}, G i.val) × (∀ i : {i // ¬ p i}, G i.val)) where
  toEquiv := Equiv.piEquivPiSubtypeProd p G
  map_mul' _ _ := rfl

/-- Split the tensor family using the actual subset and complement indices. -/
def tensorFamilySubsetEquiv :
    (PiTensorProduct k V) ≃ₗ[k]
      (PiTensorProduct k (fun i : {i // p i} => V i.val)) ⊗[k]
        (PiTensorProduct k (fun i : {i // ¬ p i} => V i.val)) :=
  (PiTensorProduct.reindex k V (Equiv.sumCompl p).symm).trans
    (PiTensorProduct.tmulEquivDep k (fun i => V (Equiv.sumCompl p i))).symm

/-- Splitting sends a pure tensor to the tensor of its two restrictions. -/
theorem tensorFamilySubsetEquiv_tprod (x : ∀ i, V i) :
    tensorFamilySubsetEquiv (k := k) (V := V) p (PiTensorProduct.tprod k x) =
      (PiTensorProduct.tprod k (fun i : {i // p i} => x i.val)) ⊗ₜ[k]
        (PiTensorProduct.tprod k (fun i : {i // ¬ p i} => x i.val)) := by
  have hr : PiTensorProduct.reindex k V (Equiv.sumCompl p).symm (PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k (fun i => x (Equiv.sumCompl p i)) :=
    PiTensorProduct.reindex_tprod (R := k) (s := V) (Equiv.sumCompl p).symm x
  exact (congrArg (PiTensorProduct.tmulEquivDep k (fun i => V (Equiv.sumCompl p i))).symm hr).trans
    (PiTensorProduct.tmulEquivDep_symm_apply k (fun i => V (Equiv.sumCompl p i))
      (fun i => x (Equiv.sumCompl p i)))

/-- Partitioning the group and tensor factors preserves their external
tensor representation in arbitrary coefficient characteristic. -/
def externalTensorFamilySubsetEquiv (ρ : ∀ i, Representation k (G i) (V i)) :
    (externalTensorFamily ρ).Equiv
      ((externalTensor (externalTensorFamily (fun i : {i // p i} => ρ i.val))
        (externalTensorFamily (fun i : {i // ¬ p i} => ρ i.val))).comp
          (piSubsetComplGroup (G := G) p).toMonoidHom) := by
  refine Representation.Equiv.mk (tensorFamilySubsetEquiv p) ?_
  intro g
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  change tensorFamilySubsetEquiv p
      (PiTensorProduct.map (fun i => ρ i (g i)) (PiTensorProduct.tprod k x)) =
    TensorProduct.map (PiTensorProduct.map (fun i : {i // p i} => ρ i.val (g i.val)))
      (PiTensorProduct.map (fun i : {i // ¬ p i} => ρ i.val (g i.val)))
      (tensorFamilySubsetEquiv p (PiTensorProduct.tprod k x))
  simp only [PiTensorProduct.map_tprod, tensorFamilySubsetEquiv_tprod, TensorProduct.map_tmul]

variable {H : Type*} [Monoid H]

/-- If a group map fixes every complementary component, partitioning its
tensor action separates an actual trivial tensor factor. -/
def externalTensorFamilySubsetTrivialEquiv
    (ρ : ∀ i, Representation k (G i) (V i)) (φ : H →* ∀ i, G i)
    (hφ : ∀ h i, ¬ p i → φ h i = 1) :
    Representation.Equiv ((externalTensorFamily ρ).comp φ)
      (Representation.tprod
        ((externalTensorFamily (fun i : {i // p i} => ρ i.val)).comp
          (MonoidHom.pi (fun i : {i // p i} => (Pi.evalMonoidHom G i.val).comp φ)))
        (Representation.trivial k H (PiTensorProduct k (fun i : {i // ¬ p i} => V i.val)))) := by
  refine Representation.Equiv.mk (tensorFamilySubsetEquiv p) ?_
  intro h
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  change tensorFamilySubsetEquiv p
      (PiTensorProduct.map (fun i => ρ i (φ h i)) (PiTensorProduct.tprod k x)) =
    TensorProduct.map (PiTensorProduct.map (fun i : {i // p i} => ρ i.val (φ h i.val)))
      LinearMap.id (tensorFamilySubsetEquiv p (PiTensorProduct.tprod k x))
  simp only [PiTensorProduct.map_tprod, tensorFamilySubsetEquiv_tprod,
    TensorProduct.map_tmul, LinearMap.id_apply]
  congr 1
  apply congrArg (PiTensorProduct.tprod k)
  funext i
  rw [hφ h i.val i.property, map_one]
  rfl

end FiniteGeneralLinear
