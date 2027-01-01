module

public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorFirstFactor
public import FiniteGeneralLinear.FiniteGroup.TensorFamilies.TensorFamilySplit

/-!
# Detecting fixed vectors in one tensor position

If a subgroup acts only on one position of a nonzero fixed tensor, that
position has a nonzero fixed vector. Split off the selected factor and
contract the remaining tensor factors against a suitable linear functional.
The argument works in arbitrary coefficient characteristic and does not
require averaging or finite-dimensional representations.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped TensorProduct

variable {k G H V W : Type*} [Field k] [Group G] [Group H]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- A nonzero tensor fixed by a subgroup acting in its second factor gives
a nonzero subgroup-fixed vector in that factor. -/
theorem exists_secondFactor_subgroup_fixed_of_externalTensor
    (ρ : Representation k G V) (τ : Representation k H W) (N : Subgroup H)
    (v : V ⊗[k] W) (hv : v ≠ 0)
    (hfix : ∀ g : N, externalTensor ρ τ (1, g.val) v = v) :
    ∃ x : W, x ≠ 0 ∧ x ∈ Representation.invariants (τ.comp N.subtype) := by
  let c := TensorProduct.comm k V W
  have hcv : c v ≠ 0 := by
    intro h
    exact hv (c.injective (by simpa only [map_zero] using h))
  apply exists_firstFactor_subgroup_fixed_of_externalTensor τ ρ N (c v) hcv
  intro g
  have he (z : V ⊗[k] W) : externalTensor τ ρ (g.val, 1) (c z) =
      c (externalTensor ρ τ (1, g.val) z) := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [c, externalTensor, Representation.tprod]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [he v, hfix g]

variable {I : Type*} [DecidableEq I] {L U : I → Type*} [∀ i, Group (L i)]
  [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]

/-- A nonzero tensor family fixed by a subgroup acting only in position `i`
has a nonzero fixed vector in that position. -/
theorem exists_tensorFamily_factor_subgroup_fixed
    (ρ : ∀ i, Representation k (L i) (U i)) (i : I) (N : Subgroup (L i))
    (v : PiTensorProduct k U) (hv : v ≠ 0)
    (hfix : ∀ g : N, externalTensorFamily ρ (Pi.mulSingle i g.val) v = v) :
    ∃ x : U i, x ≠ 0 ∧ x ∈ Representation.invariants ((ρ i).comp N.subtype) := by
  classical
  let e := externalTensorFamilySplitEquiv ρ i
  have hev : e v ≠ 0 := by
    intro h
    apply hv
    apply e.toLinearEquiv.injective
    change e v = e 0
    rw [h, map_zero]
  apply exists_secondFactor_subgroup_fixed_of_externalTensor
    (externalTensorFamily (fun j : ({i}ᶜ : Set I) => ρ j)) (ρ i) N (e v) hev
  intro g
  have he : piTailHeadGroup (G := L) i (Pi.mulSingle i g.val) = (1, g.val) := by
    apply Prod.ext
    · funext j
      have hji : (j : I) ≠ i := by
        intro h
        exact j.property (Set.mem_singleton_iff.mpr h)
      change Pi.mulSingle i g.val (j : I) = 1
      simp [hji]
    · change Pi.mulSingle i g.val i = g.val
      simp
  have h := LinearMap.congr_fun (e.isIntertwining' (Pi.mulSingle i g.val)) v
  change e (externalTensorFamily ρ (Pi.mulSingle i g.val) v) =
    externalTensor (externalTensorFamily (fun j : ({i}ᶜ : Set I) => ρ j))
    (ρ i) (piTailHeadGroup (G := L) i (Pi.mulSingle i g.val)) (e v) at h
  rw [hfix g] at h
  rw [he] at h
  exact h.symm

end FiniteGeneralLinear
