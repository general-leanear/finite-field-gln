module

public import FiniteGeneralLinear.FiniteGroup.Induction.InductionIntertwiner
public import FiniteGeneralLinear.FiniteGroup.Induction.InductionDimension
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Adjoints of the standard induction operators

The quotient inner product is the sum over the group divided by the order of
the inducing subgroup. Averaging and change of variables show that adjoints
reverse the double-coset representative and take the adjoint on the inducing
spaces.

## References

- Related induction adjunction: Carmon2023, §2.1, Theorem 2.5
(Frobenius reciprocity); Theorem 3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {G V W : Type*} [Group G] [Fintype G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (H K : Subgroup G) (ρ : Representation ℂ H V) (τ : Representation ℂ K W)

/-- The invariant quotient inner product on induction, written without a
choice of coset representatives. -/
def inducedInner (f g : InducedSpace H ρ) : ℂ :=
  (Nat.card H : ℂ)⁻¹ * ∑ x : G, inner ℂ (f.val x) (g.val x)

open Classical in
/-- For invariant inducing inner products, the normalized group sum is
exactly the sum over cosets in the lectures.
-/
theorem inducedInner_eq_coset_sum
    (hρ : ∀ a : H, ∀ v w : V, inner ℂ (ρ a v) (ρ a w) = inner ℂ v w)
    (f g : InducedSpace H ρ) :
    inducedInner H ρ f g =
      ∑ q : RightCosets H, inner ℂ (f.val q.out) (g.val q.out) := by
  let e : H × RightCosets H ≃ G :=
    { toFun := fun aq => aq.1.val * aq.2.out
      invFun := fun x => (rightCosetFactor H x, rightCoset H x)
      left_inv := by
        rintro ⟨a, q⟩
        apply Prod.ext
        · simp only [rightCosetFactor_mul, rightCosetFactor_out, mul_one]
        · change rightCoset H (a.val * q.out) = q
          rw [rightCoset_mul]
          exact Quotient.out_eq' q
      right_inv := by intro x; exact inv_mul_cancel_right _ _ }
  unfold inducedInner
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have he (a : H) (q : RightCosets H) :
      inner ℂ (f.val (e (a, q))) (g.val (e (a, q))) =
        inner ℂ (f.val q.out) (g.val q.out) := by
    change inner ℂ (f.val (a.val * q.out)) (g.val (a.val * q.out)) = _
    have hf := f.property a q.out
    have hg := g.property a q.out
    simp only [Subgroup.subtype_apply] at hf hg
    rw [hf, hg, hρ]
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]

theorem inducedInner_conj (f g : InducedSpace H ρ) :
    starRingEnd ℂ (inducedInner H ρ f g) = inducedInner H ρ g f := by
  simp [inducedInner, inner_conj_symm]

theorem inducedInner_invariant (a : G) (f g : InducedSpace H ρ) :
    inducedInner H ρ (induced H ρ a f) (induced H ρ a g) = inducedInner H ρ f g := by
  unfold inducedInner
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight a) (fun x => inner ℂ (f.val x) (g.val x))

omit [Fintype G] in
private theorem inner_move (hτ : ∀ a : K, ∀ v w : W,
    inner ℂ (τ a v) (τ a w) = inner ℂ v w) (a : K) (v w : W) :
    inner ℂ (τ a⁻¹ v) w = inner ℂ v (τ a w) := by
  have he := hτ a (τ a⁻¹ v) w
  simpa only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    Module.End.one_apply] using he.symm

open Classical in
theorem inducedInner_average (hτ : ∀ a : K, ∀ v w : W,
    inner ℂ (τ a v) (τ a w) = inner ℂ v w)
    (w : G) (L : V →ₗ[ℂ] W) (f : InducedSpace H ρ) (g : InducedSpace K τ) :
    inducedInner K τ (inductionAverage H K ρ τ w L f) g =
      ∑ x : G, inner ℂ (L (f.val (w * x))) (g.val x) := by
  unfold inducedInner
  simp only [inductionAverage_apply, sum_inner]
  rw [Finset.sum_comm]
  have he (a : K) :
      (∑ x : G, inner ℂ (τ a⁻¹ (L (f.val (w * a.val * x)))) (g.val x)) =
        ∑ x : G, inner ℂ (L (f.val (w * x))) (g.val x) := by
    simp_rw [inner_move K τ hτ]
    have hg (x : G) : τ a (g.val x) = g.val (a.val * x) := by
      simpa only [Subgroup.subtype_apply] using (g.property a x).symm
    simp_rw [hg, mul_assoc]
    exact Equiv.sum_comp (Equiv.mulLeft a.val)
      (fun x => inner ℂ (L (f.val (w * x))) (g.val x))
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]

open Classical in
theorem inducedInner_intertwiner (hτ : ∀ a : K, ∀ v w : W,
    inner ℂ (τ a v) (τ a w) = inner ℂ v w)
    (w : G) (L : V →ₗ[ℂ] W) (f : InducedSpace H ρ) (g : InducedSpace K τ) :
    inducedInner K τ (inductionIntertwiner H K ρ τ w L f) g =
      (Nat.card (intertwinerIntersection H K w) : ℂ)⁻¹ *
        ∑ x : G, inner ℂ (L (f.val (w * x))) (g.val x) := by
  have hs (c : ℂ) (z : InducedSpace K τ) :
      inducedInner K τ (c • z) g = starRingEnd ℂ c * inducedInner K τ z g := by
    simp only [inducedInner, Submodule.coe_smul, Pi.smul_apply, inner_smul_left,
      ← Finset.mul_sum]
    ring
  change inducedInner K τ
    ((Nat.card (intertwinerIntersection H K w) : ℂ)⁻¹ • inductionAverage H K ρ τ w L f) g = _
  rw [hs, inducedInner_average H K ρ τ hτ]
  simp

/-- Conjugation identifies the intersections for an operator and its reverse. -/
def intertwinerIntersectionEquiv (w : G) :
    intertwinerIntersection H K w ≃ intertwinerIntersection K H w⁻¹ where
  toFun a := ⟨⟨w * a.val.val * w⁻¹, a.property⟩, by
    change w⁻¹ * (w * a.val.val * w⁻¹) * (w⁻¹)⁻¹ ∈ K
    simp [mul_assoc]⟩
  invFun a := ⟨⟨w⁻¹ * a.val.val * w, by
    simpa only [mem_intertwinerIntersection, inv_inv] using a.property⟩, by
    change w * (w⁻¹ * a.val.val * w) * w⁻¹ ∈ H
    simp [mul_assoc]⟩
  left_inv a := by apply Subtype.ext; apply Subtype.ext; simp [mul_assoc]
  right_inv a := by apply Subtype.ext; apply Subtype.ext; simp [mul_assoc]

open Classical in
/-- Adjoint inducing maps give adjoint normalized induction operators. -/
theorem inductionIntertwiner_adjoint
    (hρ : ∀ a : H, ∀ v w : V, inner ℂ (ρ a v) (ρ a w) = inner ℂ v w)
    (hτ : ∀ a : K, ∀ v w : W, inner ℂ (τ a v) (τ a w) = inner ℂ v w)
    (w : G) (L : V →ₗ[ℂ] W) (M : W →ₗ[ℂ] V)
    (hLM : ∀ v z, inner ℂ (L v) z = inner ℂ v (M z))
    (f : InducedSpace H ρ) (g : InducedSpace K τ) :
    inducedInner K τ (inductionIntertwiner H K ρ τ w L f) g =
      inducedInner H ρ f (inductionIntertwiner K H τ ρ w⁻¹ M g) := by
  rw [← inducedInner_conj H ρ (inductionIntertwiner K H τ ρ w⁻¹ M g) f,
    inducedInner_intertwiner K H τ ρ hρ,
    inducedInner_intertwiner H K ρ τ hτ]
  simp only [map_mul, map_sum, inner_conj_symm]
  rw [Nat.card_congr (intertwinerIntersectionEquiv H K w)]
  congr 1
  · simp
  · simp_rw [hLM]
    have he := Equiv.sum_comp (Equiv.mulLeft w)
      (fun x => inner ℂ (f.val x) (M (g.val (w⁻¹ * x))))
    simpa [Equiv.mulLeft] using he

end FiniteGeneralLinear
