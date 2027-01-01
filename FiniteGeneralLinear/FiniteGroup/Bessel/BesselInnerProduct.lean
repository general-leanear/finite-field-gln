module

public import FiniteGeneralLinear.FiniteGroup.Bessel.CharacterBessel
public import FiniteGeneralLinear.FiniteGroup.Representations.InvariantInnerProduct

/-! # Bessel coefficients as invariant inner products

The normalized matrix coefficient of a nonzero character vector is the
Bessel coefficient of Carmon--Zelingher, §2.3.1. This proves
agreement
with the character-trace formula for every invariant inner product and
every nonzero vector in the character line.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V) (H : Subgroup G) (χ : Character ℂ H)
  (B : InvariantInnerProduct ρ) (v : characterSpace (ρ.comp H.subtype) χ)

/-- Inner product with a character vector transforms by the same character.

Reference: CarmonZelingher2026, §2.3.1 (the inner-product
realization of the model).
-/
theorem invariantInnerProduct_character_action (u : H) (w : V) :
    B.inner v.val (ρ u.val w) = (χ u : ℂ) * B.inner v.val w := by
  have hu := (mem_characterSpace _ _ _).mp v.property u⁻¹
  have he := B.invariant u.val (ρ u.val⁻¹ v.val) w
  simp only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    Module.End.one_apply] at he
  rw [he, show ρ u.val⁻¹ v.val = (χ u⁻¹ : ℂ) • v.val from hu, B.smul_left]
  change star (χ u⁻¹ : ℂ) * B.inner v.val w = _
  rw [character_value_conj, map_inv, Units.val_inv_eq_inv_val, inv_inv]

/-- The source's normalized character functional, written with mathlib's convention that the
inner product is linear in its second argument. -/
def innerProductCharacterFunctional :
    Representation.IntertwiningMap (ρ.comp H.subtype) (characterRepresentation χ) where
  toLinearMap :=
    { toFun := fun w => B.inner v.val w / B.inner v.val v.val
      map_add' := by
        intro w z
        let := B.toInnerProductCore
        rw [InnerProductSpace.Core.inner_add_right, add_div]
      map_smul' := by
        intro a w
        let := B.toInnerProductCore
        rw [InnerProductSpace.Core.inner_smul_right]
        exact mul_div_assoc a _ _ }
  isIntertwining' u := by
    ext w
    change B.inner v.val (ρ u.val w) / B.inner v.val v.val =
      (χ u : ℂ) * (B.inner v.val w / B.inner v.val v.val)
    rw [invariantInnerProduct_character_action]
    exact mul_div_assoc _ _ _

/-- A nonzero character vector has nonzero squared length, so its functional is normalized.

Reference: CarmonZelingher2026, §2.3.1.
-/
theorem innerProductCharacterFunctional_self (hv : v.val ≠ 0) :
    innerProductCharacterFunctional ρ H χ B v v.val = 1 := by
  exact div_self (fun hz => hv (B.definite _ hz))

variable [Module.Finite ℂ V] [Fintype H]

/-- The Bessel coefficient is the source's normalized invariant-inner-product coefficient.
This holds for every invariant form and every nonzero character vector.

Reference: CarmonZelingher2026, §2.3.1 (normalized
Bessel--Speh matrix coefficient).
-/
theorem besselCoefficient_eq_innerProduct
    (hd : Module.finrank ℂ (characterSpace (ρ.comp H.subtype) χ) = 1)
    (hv : v.val ≠ 0) (g : G) :
    besselCoefficient ρ H χ g = B.inner v.val (ρ g v.val) / B.inner v.val v.val :=
  besselCoefficient_eq_functional ρ H χ (innerProductCharacterFunctional ρ H χ B v) v
    (innerProductCharacterFunctional_self ρ H χ B v hv) hd g

end FiniteGeneralLinear
