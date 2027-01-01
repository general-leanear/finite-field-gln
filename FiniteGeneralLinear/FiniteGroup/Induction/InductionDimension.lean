module

public import FiniteGeneralLinear.FiniteGroup.Induction.Induction
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Coset coordinates and the dimension of induction

## References

- Related dimension of induced representations: Carmon2023, §2.1,
Theorem 2.5; §3.1, Propositions
  3.2–3.4.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  (H : Subgroup G)

/-- Right cosets, matching the left covariance of induced functions. -/
abbrev RightCosets := Quotient (QuotientGroup.rightRel H)

/-- The right coset represented by `g` in the quotient by `H`. -/
def rightCoset (g : G) : RightCosets H := Quotient.mk'' g

theorem rightCoset_mul (h : H) (g : G) : rightCoset H (h.val * g) = rightCoset H g := by
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  simp

/-- The subgroup factor associated to a chosen right-coset representative. -/
def rightCosetFactor (g : G) : H :=
  ⟨g * (rightCoset H g).out⁻¹,
    QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq' (rightCoset H g)))⟩

theorem rightCosetFactor_mul (h : H) (g : G) :
    rightCosetFactor H (h.val * g) = h * rightCosetFactor H g := by
  apply Subtype.ext
  change h.val * g * (rightCoset H (h.val * g)).out⁻¹ =
    h.val * (g * (rightCoset H g).out⁻¹)
  rw [rightCoset_mul, mul_assoc]

theorem rightCosetFactor_out (q : RightCosets H) : rightCosetFactor H q.out = 1 := by
  apply Subtype.ext
  change q.out * (Quotient.mk'' q.out : RightCosets H).out⁻¹ = 1
  rw [Quotient.out_eq', mul_inv_cancel]

/-- Evaluation at coset representatives gives coordinates on induction. -/
def inducedSpaceCosetEquiv (σ : Representation k H V) :
    InducedSpace H σ ≃ₗ[k] (RightCosets H → V) where
  toFun f q := f.val q.out
  invFun v := ⟨fun g => σ (rightCosetFactor H g) (v (rightCoset H g)), by
    intro h g
    change σ (rightCosetFactor H (h.val * g)) (v (rightCoset H (h.val * g))) = _
    rw [rightCoset_mul, rightCosetFactor_mul, σ.map_mul, Module.End.mul_apply]⟩
  left_inv f := by
    apply Subtype.ext
    funext g
    change σ (rightCosetFactor H g) (f.val (rightCoset H g).out) = f.val g
    have he := f.property (rightCosetFactor H g) (rightCoset H g).out
    simpa [rightCosetFactor] using he.symm
  right_inv v := by
    funext q
    change σ (rightCosetFactor H q.out) (v (Quotient.mk'' q.out)) = v q
    rw [rightCosetFactor_out, Quotient.out_eq', σ.map_one]
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The usual dimension formula, valid also for the zero representation. -/
theorem finrank_induced [Finite G] [Module.Finite k V] (σ : Representation k H V) :
    Module.finrank k (InducedSpace H σ) = H.index * Module.finrank k V := by
  let := Fintype.ofFinite (RightCosets H)
  rw [(inducedSpaceCosetEquiv H σ).finrank_eq, Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  congr 1
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel H)

end FiniteGeneralLinear
