module

public import FiniteGeneralLinear.FiniteGroup.Mackey.Mackey
public import FiniteGeneralLinear.FiniteGroup.Induction.InductionDimension

/-!
# Translation and reconstruction in induction coset coordinates

Right translation permutes the cosets indexing induced functions. Every
induced function is the sum of its translated delta sections over these
cosets, with no division by the subgroup order. These constructions support
Frobenius reciprocity and induction duality in arbitrary characteristic.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {H : Subgroup G}

/-- Right translation on the right cosets `H \ G`. -/
def rightCosetTranslation (H : Subgroup G) (a : G) : RightCosets H ≃ RightCosets H where
  toFun := Quotient.map' (fun g => g * a) (by
    intro x y h
    rw [QuotientGroup.rightRel_apply] at h ⊢
    have he : (y * a) * (x * a)⁻¹ = y * x⁻¹ := by group
    rwa [he])
  invFun := Quotient.map' (fun g => g * a⁻¹) (by
    intro x y h
    rw [QuotientGroup.rightRel_apply] at h ⊢
    have he : (y * a⁻¹) * (x * a⁻¹)⁻¹ = y * x⁻¹ := by group
    rwa [he])
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | h g => simp only [Quotient.map'_mk, mul_assoc, mul_inv_cancel, mul_one]
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | h g => simp only [Quotient.map'_mk, mul_assoc, inv_mul_cancel, mul_one]

/-- Translation of a represented coset is represented by the translated element. -/
theorem rightCosetTranslation_mk (H : Subgroup G) (a g : G) :
    rightCosetTranslation H a (rightCoset H g) = rightCoset H (g * a) := rfl

variable [Fintype (RightCosets H)]

/-- Every induced function is the sum of its delta-function translates over
coset representatives. Unlike the sum over the whole group, this formula does
not multiply the function by the subgroup order. -/
theorem modularInduction_reconstruction (ρ : Representation k H V) (f : InducedSpace H ρ) :
    ∑ q : RightCosets H, induced H ρ q.out⁻¹ (inductionDelta ρ (f.val q.out)) = f := by
  classical
  apply (inducedSpaceCosetEquiv H ρ).injective
  funext q
  change (∑ r : RightCosets H, induced H ρ r.out⁻¹ (inductionDelta ρ (f.val r.out))).val q.out =
    f.val q.out
  simp only [Submodule.coe_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single q]
  · change (inductionDelta ρ (f.val q.out)).val (q.out * q.out⁻¹) = f.val q.out
    rw [mul_inv_cancel]
    simpa using inductionDelta_apply_mem ρ (f.val q.out) (1 : H)
  · intro r _ hr
    have hm : q.out * r.out⁻¹ ∉ H := by
      intro hm
      apply hr
      have he : rightCoset H r.out = rightCoset H q.out :=
        Quotient.sound (QuotientGroup.rightRel_apply.mpr hm)
      simpa only [rightCoset, Quotient.out_eq'] using he
    change (inductionDelta ρ (f.val r.out)).val (q.out * r.out⁻¹) = 0
    exact inductionDelta_apply_not_mem ρ (f.val r.out) _ hm
  · simp

end FiniteGeneralLinear
