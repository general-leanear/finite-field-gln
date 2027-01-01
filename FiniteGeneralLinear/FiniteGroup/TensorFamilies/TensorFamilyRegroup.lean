module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorProduct

/-!
# Regrouping tensor families

Tensor products indexed by a finite sigma type are naturally equivalent to
the iterated tensor product. The basis construction is proved to send every
pure tensor to the corresponding nested pure tensor, so it also intertwines
arbitrary families of group representations. No characteristic restriction
or semisimplicity is used.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped TensorProduct
open PiTensorProduct Module

section Reindex

variable {k I J : Type*} [CommRing k] {G V : I → Type*}
  [∀ i, Group (G i)] [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- Reindex a dependent product of groups. -/
def piReindexGroup (e : I ≃ J) : (∀ i, G i) ≃* (∀ j, G (e.symm j)) where
  toEquiv := Equiv.piCongrLeft' G e
  map_mul' _ _ := rfl

/-- Reindexing an external tensor family preserves its representation. -/
def externalTensorFamilyReindexEquiv (ρ : ∀ i, Representation k (G i) (V i)) (e : I ≃ J) :
    (externalTensorFamily ρ).Equiv
      ((externalTensorFamily (fun j => ρ (e.symm j))).comp
        (piReindexGroup (G := G) e).toMonoidHom) := by
  refine Representation.Equiv.mk (PiTensorProduct.reindex k V e) ?_
  intro g
  change (PiTensorProduct.reindex k V e).toLinearMap.comp
      (PiTensorProduct.map (fun i => ρ i (g i))) =
    (PiTensorProduct.map (fun j => ρ (e.symm j) (g (e.symm j)))).comp
      (PiTensorProduct.reindex k V e).toLinearMap
  exact (PiTensorProduct.map_comp_reindex_eq (fun i => ρ i (g i)) e).symm

end Reindex

variable {R I : Type*} [CommSemiring R] [Finite I] {J : I → Type*} [∀ i, Finite (J i)]
  {M : (Σ i, J i) → Type*} [∀ p, AddCommMonoid (M p)] [∀ p, Module R (M p)]
  {κ : (Σ i, J i) → Type*}
  (b : ∀ p, Basis (κ p) R (M p))

/-- Regroup a sigma-indexed tensor product using bases in the factors. -/
def tensorSigmaRegroup :
    (⨂[R] p : Σ i, J i, M p) ≃ₗ[R] (⨂[R] i, ⨂[R] j, M ⟨i, j⟩) :=
  (Basis.piTensorProduct b).equiv
    (Basis.piTensorProduct (fun i => Basis.piTensorProduct (fun j => b ⟨i, j⟩)))
    (Equiv.piCurry (fun i j => κ ⟨i, j⟩))

/-- The regrouping map sends a pure tensor to the nested pure tensor. -/
theorem tensorSigmaRegroup_tprod (x : ∀ p, M p) :
    tensorSigmaRegroup b (⨂ₜ[R] p, x p) = ⨂ₜ[R] i, (⨂ₜ[R] j, x ⟨i, j⟩) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let : ∀ i, Fintype (J i) := fun i => Fintype.ofFinite (J i)
  let bn := Basis.piTensorProduct (fun i => Basis.piTensorProduct (fun j => b ⟨i, j⟩))
  apply bn.repr.injective
  ext p
  let bf := Basis.piTensorProduct b
  let e := Equiv.piCurry (fun i j => κ ⟨i, j⟩)
  have hcoord (y : ⨂[R] p : Σ i, J i, M p) :
      bn.repr (tensorSigmaRegroup b y) p = bf.repr y (e.symm p) := by
    have h := (bn.reindex e.symm).repr.apply_symm_apply (bf.repr y)
    have h' := congrArg (fun f => f (e.symm p)) h
    change (bn.reindex e.symm).repr (tensorSigmaRegroup b y) (e.symm p) = _ at h'
    simpa only [Basis.repr_reindex_apply, Equiv.symm_symm, Equiv.apply_symm_apply] using h'
  rw [hcoord]
  dsimp [bf, bn, e]
  simp only [Basis.piTensorProduct_repr_tprod_apply]
  rw [Fintype.prod_sigma]
  rfl

variable {k I : Type*} [CommRing k] [Finite I] {J : I → Type*} [∀ i, Finite (J i)]
  {G V : (Σ i, J i) → Type*} [∀ p, Group (G p)]
  [∀ p, AddCommGroup (V p)] [∀ p, Module k (V p)]
  {κ : (Σ i, J i) → Type*}
  (b : ∀ p, Basis (κ p) k (V p))

/-- Curry a dependent product of groups into an iterated product. -/
def piSigmaGroup : (∀ p, G p) ≃* (∀ i, ∀ j, G ⟨i, j⟩) where
  toEquiv := Equiv.piCurry (fun i j => G ⟨i, j⟩)
  map_mul' _ _ := rfl

/-- Regrouping external tensor families intertwines the corresponding
group actions under the dependent product equivalence. -/
def externalTensorSigmaEquiv (ρ : ∀ p, Representation k (G p) (V p)) :
    (externalTensorFamily ρ).Equiv
      ((externalTensorFamily (fun i => externalTensorFamily (fun j => ρ ⟨i, j⟩))).comp
        (piSigmaGroup (G := G)).toMonoidHom) := by
  refine Representation.Equiv.mk (tensorSigmaRegroup b) ?_
  intro g
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  change tensorSigmaRegroup b
      (PiTensorProduct.map (fun p => ρ p (g p)) (PiTensorProduct.tprod k x)) =
    PiTensorProduct.map (fun i => PiTensorProduct.map (fun j => ρ ⟨i, j⟩ (g ⟨i, j⟩)))
      (tensorSigmaRegroup b (PiTensorProduct.tprod k x))
  simp only [PiTensorProduct.map_tprod, tensorSigmaRegroup_tprod]

/-- Regroup a product whose factors are indexed by an enumeration of a
sigma type. -/
def piIndexedSigmaGroup {L : Type*} (e : L ≃ Σ i, J i) :
    (∀ l, G (e l)) ≃* (∀ i, ∀ j, G ⟨i, j⟩) :=
  (piReindexGroup (G := G) e.symm).symm.trans (piSigmaGroup (G := G))

/-- Regroup an enumerated tensor family into its two nested families. -/
def externalTensorIndexedSigmaEquiv {L : Type*} (ρ : ∀ p, Representation k (G p) (V p))
    (e : L ≃ Σ i, J i) :
    (externalTensorFamily (fun l => ρ (e l))).Equiv
      ((externalTensorFamily (fun i => externalTensorFamily (fun j => ρ ⟨i, j⟩))).comp
        (piIndexedSigmaGroup (G := G) e).toMonoidHom) := by
  let eg := piReindexGroup (G := G) e.symm
  let r := externalTensorFamilyReindexEquiv ρ e.symm
  let t := externalTensorSigmaEquiv b ρ
  refine Representation.Equiv.mk (r.symm.toLinearEquiv.trans t.toLinearEquiv) ?_
  intro g
  apply LinearMap.ext
  intro x
  have hr := congrArg (fun f => f x) (r.symm.isIntertwining' (eg.symm g))
  have ht := congrArg (fun f => f (r.symm x)) (t.isIntertwining' (eg.symm g))
  change r.symm ((externalTensorFamily (fun l => ρ (e l))) (eg (eg.symm g)) x) =
    (externalTensorFamily ρ) (eg.symm g) (r.symm x) at hr
  rw [eg.apply_symm_apply] at hr
  change t ((externalTensorFamily ρ) (eg.symm g) (r.symm x)) =
    (externalTensorFamily (fun i => externalTensorFamily (fun j => ρ ⟨i, j⟩)))
      (piSigmaGroup (eg.symm g)) (t (r.symm x)) at ht
  exact (congrArg t hr).trans ht

end FiniteGeneralLinear
