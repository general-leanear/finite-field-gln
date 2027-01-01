module

public import FiniteGeneralLinear.FiniteGroup.Representations.InvariantInnerProduct
public import FiniteGeneralLinear.FiniteGroup.Induction.InductionAdjoint
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.UnitaryTensor

/-! # The invariant inner products used in the Speh
convolution

The tensor product has the product form. Parabolic induction has the
sum of this form over left cosets, equivalently the group sum divided
by the order of the inducing subgroup. These are the explicit choices
in Carmon--Zelingher, §3.2.3, Lemma 3.7.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {G K V W : Type*} [Group G] [Group K]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ G V) (τ : Representation ℂ K W)

/-- The invariant product inner product on the external tensor product. -/
def tensorInvariantInnerProduct (B : InvariantInnerProduct ρ) (C : InvariantInnerProduct τ) :
    InvariantInnerProduct (externalTensor ρ τ) := by
  letI := B.toInnerProductCore.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore B.toInnerProductCore.toCore
  letI := C.toInnerProductCore.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore C.toInnerProductCore.toCore
  exact
    { InnerProductSpace.toCore with
      invariant := externalTensor_inner ρ τ B.invariant C.invariant }

open scoped TensorProduct in
/-- The tensor form is the product on pure tensors.

Reference: CarmonZelingher2026, §3.2.3, proof of Lemma 3.7.
-/
theorem tensorInvariantInnerProduct_tmul (B : InvariantInnerProduct ρ)
    (C : InvariantInnerProduct τ) (v v' : V) (w w' : W) :
    (tensorInvariantInnerProduct ρ τ B C).inner (v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] w') =
      B.inner v v' * C.inner w w' := by
  let := B.toInnerProductCore.toNormedAddCommGroup
  let := InnerProductSpace.ofCore B.toInnerProductCore.toCore
  let := C.toInnerProductCore.toNormedAddCommGroup
  let := InnerProductSpace.ofCore C.toInnerProductCore.toCore
  exact TensorProduct.inner_tmul ℂ v v' w w'

variable [Fintype G] (H : Subgroup G) (σ : Representation ℂ H V)

/-- The invariant quotient inner product on the actual induced-function space. -/
def inducedInvariantInnerProduct (B : InvariantInnerProduct σ) :
    InvariantInnerProduct (induced H σ) := by
  letI := B.toInnerProductCore.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore B.toInnerProductCore.toCore
  refine
    { inner := inducedInner H σ
      conj_inner_symm := fun f g => inducedInner_conj H σ g f
      re_inner_nonneg := ?_
      add_left := ?_
      smul_left := ?_
      definite := ?_
      invariant := inducedInner_invariant H σ }
  · intro f
    change 0 ≤ RCLike.re ((Nat.card H : ℂ)⁻¹ * ∑ x : G, inner ℂ (f.val x) (f.val x))
    change 0 ≤ (((Nat.card H : ℂ)⁻¹) * ∑ x : G, inner ℂ (f.val x) (f.val x)).re
    rw [show (Nat.card H : ℂ)⁻¹ = (((Nat.card H : ℝ)⁻¹ : ℝ) : ℂ) by simp,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [show (∑ x : G, inner ℂ (f.val x) (f.val x)).re =
      ∑ x : G, (inner ℂ (f.val x) (f.val x)).re from
        map_sum Complex.reAddGroupHom _ _]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg (fun x _ => inner_self_nonneg (𝕜 := ℂ) (x := f.val x)))
  · intro f g h
    simp only [inducedInner, Submodule.coe_add, Pi.add_apply, inner_add_left,
      Finset.sum_add_distrib, mul_add]
  · intro f g a
    simp only [inducedInner, Submodule.coe_smul, Pi.smul_apply, inner_smul_left,
      ← Finset.mul_sum]
    ring
  · intro f hf
    have hc : (Nat.card H : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    have hz : ∑ x : G, inner ℂ (f.val x) (f.val x) = 0 :=
      (mul_eq_zero.mp hf).resolve_left hc
    have hr : ∑ x : G, RCLike.re (inner ℂ (f.val x) (f.val x)) = 0 := by
      rw [← map_sum, hz, map_zero]
    have he := (Finset.sum_eq_zero_iff_of_nonneg
      (fun (x : G) (_ : x ∈ Finset.univ) =>
        inner_self_nonneg (𝕜 := ℂ) (x := f.val x))).mp hr
    apply Subtype.ext
    funext x
    have hx := he x (Finset.mem_univ x)
    rw [inner_self_re_eq_norm, norm_eq_zero, inner_self_eq_zero] at hx
    exact hx

/-- The defining group-sum formula, with the source's quotient normalization.

Reference: CarmonZelingher2026, §3.2.3, proof of Lemma 3.7.
-/
theorem inducedInvariantInnerProduct_apply (B : InvariantInnerProduct σ)
    (f g : InducedSpace H σ) :
    (inducedInvariantInnerProduct H σ B).inner f g =
      (Nat.card H : ℂ)⁻¹ * ∑ x : G, B.inner (f.val x) (g.val x) := rfl

open Classical in
/-- The invariant quotient form is exactly the paper's sum over left cosets.

Reference: CarmonZelingher2026, §3.2.3, proof of Lemma 3.7.
-/
theorem inducedInvariantInnerProduct_eq_coset_sum (B : InvariantInnerProduct σ)
    (f g : InducedSpace H σ) :
    (inducedInvariantInnerProduct H σ B).inner f g =
      ∑ q : RightCosets H, B.inner (f.val q.out) (g.val q.out) := by
  let := B.toInnerProductCore.toNormedAddCommGroup
  let := InnerProductSpace.ofCore B.toInnerProductCore.toCore
  exact inducedInner_eq_coset_sum H σ B.invariant f g

open Classical in
/-- If the first section is supported on a set of distinct cosets, only those cosets contribute
to its inner product. This is the support reduction in the source's cell-vector calculation.

Reference: CarmonZelingher2026, §3.2.3, proof of Lemma 3.7, equation
(5).
-/
theorem inducedInvariantInnerProduct_eq_supported_sum
    (B : InvariantInnerProduct σ) {I : Type*} [Fintype I] (s : I → G)
    (hs : Function.Injective (fun i => rightCoset H (s i)))
    (f g : InducedSpace H σ)
    (hf : ∀ x, (¬ ∃ i, rightCoset H x = rightCoset H (s i)) → f.val x = 0) :
    (inducedInvariantInnerProduct H σ B).inner f g =
      ∑ i, B.inner (f.val (s i)) (g.val (s i)) := by
  have hrep (x : G) : B.inner (f.val x) (g.val x) =
      B.inner (f.val (rightCoset H x).out) (g.val (rightCoset H x).out) := by
    have ha := f.property (rightCosetFactor H x) (rightCoset H x).out
    have hb := g.property (rightCosetFactor H x) (rightCoset H x).out
    simp only [Subgroup.subtype_apply, rightCosetFactor, inv_mul_cancel_right] at ha hb
    rw [ha, hb, B.invariant]
  rw [inducedInvariantInnerProduct_eq_coset_sum]
  symm
  apply Fintype.sum_of_injective (fun i => rightCoset H (s i)) hs
  · intro q hq
    have hz : f.val q.out = 0 := hf q.out (by
      rintro ⟨i, hi⟩
      apply hq
      refine ⟨i, ?_⟩
      exact hi.symm.trans (Quotient.out_eq' q))
    rw [hz]
    let := B.toInnerProductCore
    exact InnerProductSpace.Core.inner_zero_left _
  · intro i
    exact hrep (s i)

end FiniteGeneralLinear
