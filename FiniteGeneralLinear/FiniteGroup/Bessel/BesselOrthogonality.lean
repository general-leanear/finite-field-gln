module

public import FiniteGeneralLinear.FiniteGroup.Characters.ShiftedOrthogonality
public import FiniteGeneralLinear.FiniteGroup.Bessel.CharacterBessel

/-! # Orthogonality and norms of Bessel coefficients

## References

- Roditty2010, Chapter 6, §6.1, pp. 38–41; Math738Lectures, Proposition 7.22.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V W : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [Group G] [Fintype G]
  [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Module.Finite k W]
  (ρ : Representation k G V) (σ : Representation k G W)
  [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ]
  (H : Subgroup G) [Fintype H] (χ : Character k H)

open Classical in
/-- Normalized convolution with an irreducible character gives the inverse-dimension multiple of
the matching Bessel coefficient, and zero for an inequivalent irreducible. -/
theorem bessel_character_convolution (g : G) :
    (Nat.card G : k)⁻¹ * ∑ x : G,
      besselCoefficient ρ H χ (g * x) * σ.character x⁻¹ =
      (if Nonempty (ρ.Equiv σ) then (Module.finrank k V : k)⁻¹ else 0) *
        besselCoefficient ρ H χ g := by
  let c : k := if Nonempty (ρ.Equiv σ) then (Module.finrank k V : k)⁻¹ else 0
  change _ = c * _
  calc
    _ = (Fintype.card H : k)⁻¹ * ∑ u : H, (χ u : k)⁻¹ *
        ((Nat.card G : k)⁻¹ * ∑ x : G,
          ρ.character (u.val * g * x) * σ.character x⁻¹) := by
      simp only [besselCoefficient_sum, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro x _
      have hc : ρ.character (g * x * u.val) = ρ.character (u.val * g * x) := by
        rw [Representation.char_mul_comm, mul_assoc]
      rw [hc]
      ring
    _ = (Fintype.card H : k)⁻¹ * ∑ u : H,
        (χ u : k)⁻¹ * (c * ρ.character (u.val * g)) := by
      simp_rw [shifted_character_orthogonality]
      rfl
    _ = c * besselCoefficient ρ H χ g := by
      rw [besselCoefficient_sum]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [Representation.char_mul_comm ρ g u.val]
      ring

open Classical in
/-- Convolution of Bessel coefficients is diagonal in irreducible representations. -/
theorem besselCoefficient_convolution (g : G) :
    (Nat.card G : k)⁻¹ * ∑ x : G,
      besselCoefficient ρ H χ (g * x) * besselCoefficient σ H χ x⁻¹ =
      (if Nonempty (ρ.Equiv σ) then (Module.finrank k V : k)⁻¹ else 0) *
        besselCoefficient ρ H χ g := by
  let c : k := if Nonempty (ρ.Equiv σ) then (Module.finrank k V : k)⁻¹ else 0
  have hs (u : H) :
      (∑ x : G, besselCoefficient ρ H χ (g * x) * σ.character (x⁻¹ * u.val)) =
      ∑ x : G, besselCoefficient ρ H χ (g * u.val * x) * σ.character x⁻¹ := by
    simpa only [Equiv.coe_mulLeft, mul_inv_rev, inv_mul_cancel_right, mul_assoc,
      inv_mul_cancel, mul_one]
      using (Equiv.sum_comp (Equiv.mulLeft u.val)
        (fun x => besselCoefficient ρ H χ (g * x) * σ.character (x⁻¹ * u.val))).symm
  change _ = c * _
  calc
    _ = (Fintype.card H : k)⁻¹ * ∑ u : H, (χ u : k)⁻¹ *
        ((Nat.card G : k)⁻¹ * ∑ x : G,
          besselCoefficient ρ H χ (g * x) * σ.character (x⁻¹ * u.val)) := by
      simp only [besselCoefficient_sum σ, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = (Fintype.card H : k)⁻¹ * ∑ u : H,
        (χ u : k)⁻¹ * (c * besselCoefficient ρ H χ (g * u.val)) := by
      simp_rw [hs, bessel_character_convolution]
      rfl
    _ = c * besselCoefficient ρ H χ g := by
      simp_rw [besselCoefficient_right]
      have he (u : H) : (χ u : k)⁻¹ * (c * ((χ u : k) * besselCoefficient ρ H χ g)) =
          c * besselCoefficient ρ H χ g := by
        calc
          _ = ((χ u : k)⁻¹ * (χ u : k)) * (c * besselCoefficient ρ H χ g) := by ring
          _ = _ := by rw [inv_mul_cancel₀ (Units.ne_zero _), one_mul]
      simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

end FiniteGeneralLinear
