module

public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterSpaces

/-! # Character averaging in subgroup product coordinates

If multiplication identifies `H × Y` with `S`, and a functional already
transforms by the character on `H`, the normalized character average over
`S` is precisely its normalized unweighted average over `Y`.

## References

- Related character projections and averaging: Math738Lectures, Chapter 2, “Harmonic analysis for
  finite groups.”
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {K G V : Type*} [Field K] [CharZero K] [Group G]
  [AddCommGroup V] [Module K V]
  (ρ : Representation K G V) (S H Y : Subgroup G)
  [Fintype S] [Finite H] [Fintype Y]
  (hHS : H ≤ S) (hYS : Y ≤ S) (χ : Character K S)
  (e : H × Y ≃ S) (he : ∀ h y, (e (h, y)).val = h.val * y.val)

include e he in
/-- The weighted form, allowing a nontrivial character on the cross group.
This is needed when splitting the rectangular radical between two ranks.
-/
theorem functional_characterProjection_factorization_weighted (φ : Module.Dual K V)
    (hφ : ∀ (h : H) (v : V),
      φ (ρ h.val v) = (χ (Subgroup.inclusion hHS h) : K) * φ v) (v : V) :
    φ (characterProjection (ρ.comp S.subtype) χ v) =
      (Fintype.card Y : K)⁻¹ * ∑ y : Y,
        (χ (Subgroup.inclusion hYS y) : K)⁻¹ * φ (ρ y.val v) := by
  classical
  let := Fintype.ofFinite H
  have hchar (h : H) (y : Y) :
      χ (e (h, y)) =
        χ (Subgroup.inclusion hHS h) * χ (Subgroup.inclusion hYS y) := by
    have hp : e (h, y) = Subgroup.inclusion hHS h * Subgroup.inclusion hYS y :=
      Subtype.ext (he h y)
    rw [hp, map_mul]
  have hs : (∑ s : S, (χ s : K)⁻¹ * φ (ρ s.val v)) =
      (Fintype.card H : K) * ∑ y : Y,
        (χ (Subgroup.inclusion hYS y) : K)⁻¹ * φ (ρ y.val v) := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have ht (h : H) (y : Y) :
        (χ (e (h, y)) : K)⁻¹ * φ (ρ (e (h, y)).val v) =
          (χ (Subgroup.inclusion hYS y) : K)⁻¹ * φ (ρ y.val v) := by
      rw [hchar, he, ρ.map_mul, Module.End.mul_apply, hφ, Units.val_mul, mul_inv_rev]
      field_simp
    simp_rw [ht]
    simp
  have hc : (Fintype.card S : K) = (Fintype.card H : K) * (Fintype.card Y : K) := by
    exact_mod_cast (Fintype.card_congr e).symm.trans (Fintype.card_prod H Y)
  rw [characterProjection_apply, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul, MonoidHom.comp_apply, Subgroup.subtype_apply]
  rw [hs, hc, mul_inv_rev, mul_assoc,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := H)))]

include e he in
/-- The finite product change of variables, including its exact normalization. -/
theorem functional_characterProjection_factorization (φ : Module.Dual K V)
    (hφ : ∀ (h : H) (v : V),
      φ (ρ h.val v) = (χ (Subgroup.inclusion hHS h) : K) * φ v)
    (hχY : ∀ y : Y, χ (Subgroup.inclusion hYS y) = 1) (v : V) :
    φ (characterProjection (ρ.comp S.subtype) χ v) =
      (Fintype.card Y : K)⁻¹ * ∑ y : Y, φ (ρ y.val v) := by
  classical
  let := Fintype.ofFinite H
  have hchar (h : H) (y : Y) :
      χ (e (h, y)) = χ (Subgroup.inclusion hHS h) := by
    have hp : e (h, y) = Subgroup.inclusion hHS h * Subgroup.inclusion hYS y :=
      Subtype.ext (he h y)
    rw [hp, map_mul, hχY, mul_one]
  have hs : (∑ s : S, (χ s : K)⁻¹ * φ (ρ s.val v)) =
      (Fintype.card H : K) * ∑ y : Y, φ (ρ y.val v) := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have ht (h : H) (y : Y) :
        (χ (e (h, y)) : K)⁻¹ * φ (ρ (e (h, y)).val v) = φ (ρ y.val v) := by
      rw [hchar, he, ρ.map_mul, Module.End.mul_apply, hφ,
        ← mul_assoc, inv_mul_cancel₀ (χ (Subgroup.inclusion hHS h)).ne_zero, one_mul]
    simp_rw [ht]
    simp
  have hc : (Fintype.card S : K) = (Fintype.card H : K) * (Fintype.card Y : K) := by
    exact_mod_cast (Fintype.card_congr e).symm.trans (Fintype.card_prod H Y)
  rw [characterProjection_apply, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul, MonoidHom.comp_apply, Subgroup.subtype_apply]
  rw [hs, hc, mul_inv_rev, mul_assoc,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := H)))]

end FiniteGeneralLinear
