module

public import FiniteGeneralLinear.FiniteGroup.Bessel.CharacterBessel
public import FiniteGeneralLinear.FiniteGroup.Characters.ClassSum

/-! # Character averages of central scalar kernels

The normalized left character average of a class function is a bi-character
function. Averaging a kernel does not change its pairing with a function
transforming by the inverse character. On an irreducible representation with
a one-dimensional character space, the central scalar is this Bessel pairing.

These statements are purely finite-group identities. In particular, they
allow a central Gauss operator to be evaluated through an explicit Whittaker
average of its kernel without choosing an invariant inner product.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G : Type*} [Field k] [Group G]
  (H : Subgroup G) [Fintype H] (χ : Character k H)

/-- The normalized left average of a scalar kernel against a subgroup character. -/
def leftCharacterAverage (f : G → k) (g : G) : k :=
  (Fintype.card H : k)⁻¹ * ∑ u : H, (χ u : k)⁻¹ * f (u.val * g)

/-- Left character averaging gives left character covariance. -/
theorem leftCharacterAverage_left (f : G → k) (a : H) (g : G) :
    leftCharacterAverage H χ f (a.val * g) =
      (χ a : k) * leftCharacterAverage H χ f g := by
  classical
  have hs : (∑ u : H, (χ u : k)⁻¹ * f (u.val * (a.val * g))) =
      (χ a : k) * ∑ u : H, (χ u : k)⁻¹ * f (u.val * g) := by
    calc
      _ = ∑ u : H, (χ (u * a⁻¹) : k)⁻¹ *
          f ((u * a⁻¹).val * (a.val * g)) :=
        (Equiv.sum_comp (Equiv.mulRight a⁻¹) _).symm
      _ = ∑ u : H, (χ a : k) * ((χ u : k)⁻¹ * f (u.val * g)) := by
        apply Finset.sum_congr rfl
        intro u _
        simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val,
          mul_inv_rev, inv_inv, Subgroup.coe_mul, Subgroup.coe_inv]
        simp only [mul_assoc, inv_mul_cancel_left]
      _ = _ := (Finset.mul_sum ..).symm
  unfold leftCharacterAverage
  rw [hs]
  ring

/-- For a class kernel, its left character average also transforms on the right. -/
theorem leftCharacterAverage_right_of_class (f : G → k)
    (hf : ∀ g h, f (h * g * h⁻¹) = f g) (a : H) (g : G) :
    leftCharacterAverage H χ f (g * a.val) =
      (χ a : k) * leftCharacterAverage H χ f g := by
  classical
  have hs : (∑ u : H, (χ u : k)⁻¹ * f (u.val * (g * a.val))) =
      (χ a : k) * ∑ u : H, (χ u : k)⁻¹ * f (u.val * g) := by
    calc
      _ = ∑ u : H, (χ (a⁻¹ * u) : k)⁻¹ *
          f ((a⁻¹ * u).val * (g * a.val)) :=
        (Equiv.sum_comp (Equiv.mulLeft a⁻¹) _).symm
      _ = ∑ u : H, (χ a : k) * ((χ u : k)⁻¹ * f (u.val * g)) := by
        apply Finset.sum_congr rfl
        intro u _
        have he : f ((a⁻¹ * u).val * (g * a.val)) = f (u.val * g) := by
          simpa only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv, mul_assoc] using
            hf (u.val * g) a.val⁻¹
        rw [he]
        simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val,
          mul_inv_rev, inv_inv]
        ring
      _ = _ := (Finset.mul_sum ..).symm
  unfold leftCharacterAverage
  rw [hs]
  ring

/-- The character average of a class function is bi-equivariant. -/
theorem leftCharacterAverage_isBiCharacter (f : G → k)
    (hf : ∀ g h, f (h * g * h⁻¹) = f g) :
    IsBiCharacter χ (leftCharacterAverage H χ f) := by
  intro a b g
  rw [leftCharacterAverage_right_of_class H χ f hf,
    leftCharacterAverage_left]
  ring

variable [CharZero k]

/-- Averaging a function that already has the character covariance fixes it. -/
theorem leftCharacterAverage_eq_self (f : G → k)
    (hf : ∀ (u : H) g, f (u.val * g) = (χ u : k) * f g) (g : G) :
    leftCharacterAverage H χ f g = f g := by
  classical
  unfold leftCharacterAverage
  simp_rw [hf, ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), one_mul]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

/-- Character averaging is idempotent. -/
theorem leftCharacterAverage_idempotent (f : G → k) (g : G) :
    leftCharacterAverage H χ (leftCharacterAverage H χ f) g =
      leftCharacterAverage H χ f g :=
  leftCharacterAverage_eq_self H χ _ (leftCharacterAverage_left H χ f) g

/-- A class kernel can be averaged on both sides with the same normalization. -/
theorem leftCharacterAverage_eq_double (f : G → k)
    (hf : ∀ g h, f (h * g * h⁻¹) = f g) (g : G) :
    leftCharacterAverage H χ f g =
      (Fintype.card H : k)⁻¹ * (Fintype.card H : k)⁻¹ *
        ∑ u : H, ∑ v : H,
          (χ u : k)⁻¹ * (χ v : k)⁻¹ * f (u.val * g * v.val) := by
  classical
  have hs : (Fintype.card H : k)⁻¹ *
      ∑ v : H, (χ v : k)⁻¹ * leftCharacterAverage H χ f (g * v.val) =
        leftCharacterAverage H χ f g := by
    simp_rw [leftCharacterAverage_right_of_class H χ f hf,
      ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), one_mul]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
  rw [← hs]
  unfold leftCharacterAverage
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [mul_assoc u.val g v.val]
  ring

variable [Fintype G]

/-- Pairing against the inverse character is unchanged by character averaging. -/
theorem sum_leftCharacterAverage_mul (f B : G → k)
    (hB : ∀ (u : H) g, B (u.val * g) = (χ u : k)⁻¹ * B g) :
    (∑ g : G, leftCharacterAverage H χ f g * B g) =
      ∑ g : G, f g * B g := by
  classical
  have hs (u : H) :
      (∑ g : G, (χ u : k)⁻¹ * f (u.val * g) * B g) =
        ∑ g : G, f g * B g := by
    calc
      _ = ∑ g : G, (χ u : k)⁻¹ * f (u.val * (u.val⁻¹ * g)) *
          B (u.val⁻¹ * g) :=
        (Equiv.sum_comp (Equiv.mulLeft u.val⁻¹) _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro g _
        have he : B (u.val⁻¹ * g) = (χ u : k) * B g := by
          simpa only [Subgroup.coe_inv, map_inv, Units.val_inv_eq_inv_val, inv_inv] using
            hB u⁻¹ g
        rw [mul_inv_cancel_left, he]
        calc
          _ = ((χ u : k)⁻¹ * (χ u : k)) * (f g * B g) := by ring
          _ = _ := by rw [inv_mul_cancel₀ (Units.ne_zero _), one_mul]
  calc
    _ = (Fintype.card H : k)⁻¹ * ∑ u : H,
        ∑ g : G, (χ u : k)⁻¹ * f (u.val * g) * B g := by
      simp only [leftCharacterAverage, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro g _
      ring
    _ = ∑ g : G, f g * B g := by
      simp_rw [hs]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

variable {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
  [IsAlgClosed k] (ρ : Representation k G V) [Representation.IsIrreducible ρ]

/-- Trace of the central operator against the character projector computes its
Bessel pairing, including the multiplicity of the character space. -/
theorem sum_classFunction_mul_besselCoefficient (f : G → k)
    (hf : ∀ g h, f (h * g * h⁻¹) = f g) :
    (∑ g : G, f g * besselCoefficient ρ H χ g) =
      classSumScalar ρ f *
        (Module.finrank k (characterSpace (ρ.comp H.subtype) χ) : k) := by
  classical
  have hop : (∑ g : G, f g • ρ g) = classSumScalar ρ f • (1 : Module.End k V) := by
    have he := congrArg (fun T : ρ.IntertwiningMap ρ => T.toLinearMap)
      (classSum_eq_scalar ρ f hf)
    exact he
  calc
    _ = LinearMap.trace k V
        ((∑ g : G, f g • ρ g) * characterProjection (ρ.comp H.subtype) χ) := by
      simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul,
        smul_eq_mul, besselCoefficient]
    _ = classSumScalar ρ f * besselCoefficient ρ H χ 1 := by
      rw [hop]
      simp only [smul_mul_assoc, one_mul, map_smul, smul_eq_mul,
        besselCoefficient, map_one]
    _ = _ := by rw [besselCoefficient_one]

/-- With a one-dimensional character space, the class-sum scalar is its
normalized Bessel pairing. -/
theorem classSumScalar_eq_sum_besselCoefficient (f : G → k)
    (hf : ∀ g h, f (h * g * h⁻¹) = f g)
    (hd : Module.finrank k (characterSpace (ρ.comp H.subtype) χ) = 1) :
    classSumScalar ρ f = ∑ g : G, f g * besselCoefficient ρ H χ g := by
  rw [sum_classFunction_mul_besselCoefficient H χ ρ f hf, hd, Nat.cast_one, mul_one]

/-- A central scalar is computed by the Whittaker average of its kernel paired
with the inverse-character Bessel coefficient. -/
theorem classSumScalar_eq_sum_characterAverage_bessel (f : G → k)
    (hf : ∀ g h, f (h * g * h⁻¹) = f g)
    (hd : Module.finrank k (characterSpace (ρ.comp H.subtype) χ⁻¹) = 1) :
    classSumScalar ρ f = ∑ g : G,
      leftCharacterAverage H χ f g * besselCoefficient ρ H χ⁻¹ g := by
  rw [sum_leftCharacterAverage_mul H χ f (besselCoefficient ρ H χ⁻¹)]
  · exact classSumScalar_eq_sum_besselCoefficient H χ⁻¹ ρ f hf hd
  · intro u g
    simpa only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val] using
      besselCoefficient_left ρ H χ⁻¹ u g

end FiniteGeneralLinear
