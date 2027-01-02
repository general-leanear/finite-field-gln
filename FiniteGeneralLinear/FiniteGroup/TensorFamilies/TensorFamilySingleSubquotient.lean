module

public import FiniteGeneralLinear.FiniteGroup.TensorFamilies.TensorFamilySplit
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.InductionTrivialTensor
public import FiniteGeneralLinear.FiniteGroup.Induction.InductionRelabeling
public import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-!
# Subquotients after restricting a tensor family to one group factor

Restriction to one factor leaves all other tensor positions trivial.
Splitting the selected tensor factor and contracting the finite-dimensional
remaining tensor shows that an irreducible subquotient already occurs in
the selected original representation. This uses the existing contraction
argument for induced representations and does not require semisimplicity.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped TensorProduct

variable {k H U W X : Type*} [Field k] [Group H]
  [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X]

/-- A finite-dimensional trivial tensor factor adds no irreducible
subquotients, including without an ambient induction. -/
theorem irreducible_subquotient_trivialTensor [Module.Finite k W]
    (ρ : Representation k H U) (π : Representation k H X)
    [Representation.IsIrreducible π]
    (hπ : IsSubquotient π (ρ.tprod (Representation.trivial k H W))) :
    IsSubquotient π ρ := by
  have ht := hπ.trans (IsSubrepresentation.of_equiv
    (inducedTopEquiv (ρ.tprod (Representation.trivial k H W))).symm).isSubquotient
  have h := irreducible_subquotient_induced_trivialTensor (⊤ : Subgroup H)
    (ρ.comp (⊤ : Subgroup H).subtype) π ht
  exact h.trans (IsSubrepresentation.of_equiv (inducedTopEquiv ρ)).isSubquotient

variable {I : Type*} [DecidableEq I] {G V : I → Type*}
  [∀ i, Group (G i)] [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- Restricting an external tensor family to one group factor gives its
original representation tensored with the remaining, now trivial, factors. -/
def externalTensorFamilySingleEquiv
    (ρ : ∀ i, Representation k (G i) (V i)) (i : I) :
    Representation.Equiv
      ((externalTensorFamily ρ).comp (MonoidHom.mulSingle G i))
      ((ρ i).tprod (Representation.trivial k (G i)
        (PiTensorProduct k (fun j : ({i}ᶜ : Set I) => V j)))) := by
  let e := externalTensorFamilySplitEquiv ρ i
  let c := TensorProduct.comm k (PiTensorProduct k (fun j : ({i}ᶜ : Set I) => V j)) (V i)
  refine Representation.Equiv.mk (e.toLinearEquiv.trans c) ?_
  intro g
  apply LinearMap.ext
  intro v
  have hg : piTailHeadGroup (G := G) i (Pi.mulSingle i g) = (1, g) := by
    apply Prod.ext
    · funext j
      have hji : (j : I) ≠ i := by
        intro h
        exact j.property (Set.mem_singleton_iff.mpr h)
      change Pi.mulSingle i g (j : I) = 1
      simp [hji]
    · change Pi.mulSingle i g i = g
      simp
  have he := LinearMap.congr_fun (e.isIntertwining' (Pi.mulSingle i g)) v
  change e (externalTensorFamily ρ (Pi.mulSingle i g) v) =
    externalTensor (externalTensorFamily (fun j : ({i}ᶜ : Set I) => ρ j)) (ρ i)
      (piTailHeadGroup (G := G) i (Pi.mulSingle i g)) (e v) at he
  rw [hg] at he
  change c (e (externalTensorFamily ρ (Pi.mulSingle i g) v)) =
    (ρ i).tprod (Representation.trivial k (G i) _) g (c (e v))
  rw [he]
  generalize e v = z
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [c, externalTensor, Representation.tprod]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A scalar action in one position acts by the same scalar on the tensor
family when all other group factors are the identity. -/
theorem externalTensorFamily_single_eq_smul
    (ρ : ∀ i, Representation k (G i) (V i)) (i : I) (g : G i) (a : k)
    (h : ∀ x, ρ i g x = a • x) (v : PiTensorProduct k V) :
    externalTensorFamily ρ (Pi.mulSingle i g) v = a • v := by
  have he : externalTensorFamily ρ (Pi.mulSingle i g) =
      a • (LinearMap.id : PiTensorProduct k V →ₗ[k] PiTensorProduct k V) := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    change PiTensorProduct.map (fun r => ρ r (Pi.mulSingle i g r))
      (PiTensorProduct.tprod k x) = a • PiTensorProduct.tprod k x
    rw [PiTensorProduct.map_tprod]
    have hx : (fun r => ρ r (Pi.mulSingle i g r) (x r)) =
        Function.update x i (a • x i) := by
      funext r
      by_cases hr : r = i
      · subst r
        simpa using h (x i)
      · simp [hr]
    rw [hx, (PiTensorProduct.tprod k).map_update_smul, Function.update_eq_self]
    simp only [RingHom.id_apply]
  exact LinearMap.congr_fun he v

/-- An irreducible subquotient after restriction to one factor of a
finite tensor family occurs in that original factor. -/
theorem irreducible_subquotient_tensorFamily_single [Finite I]
    [∀ i, Module.Finite k (V i)]
    (ρ : ∀ i, Representation k (G i) (V i)) (i : I)
    (π : Representation k (G i) X) [Representation.IsIrreducible π]
    (hπ : IsSubquotient π ((externalTensorFamily ρ).comp (MonoidHom.mulSingle G i))) :
    IsSubquotient π (ρ i) := by
  have h := hπ.trans
    (IsSubrepresentation.of_equiv (externalTensorFamilySingleEquiv ρ i)).isSubquotient
  exact irreducible_subquotient_trivialTensor (ρ i) π h

end FiniteGeneralLinear
