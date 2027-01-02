module

public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.GelfandTrick
public import FiniteGeneralLinear.FiniteGroup.Characters.ComplexCharacters

/-!
# Bessel coefficients from character projections

The trace formula is independent of a choice of invariant inner product.
When the character eigenspace has dimension one it is the normalized
matrix coefficient of its unique line.

## References

- Carmon2023, §4.2, Whittaker and Bessel-vector setup; Roditty2010,
Chapter 6, §6.1, pp. 38–41;
  Math738Lectures, Chapter 6, “Bessel functions,” and Chapter 7, Proposition 7.21.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V : Type*} [Field k] [CharZero k] [Group G]
  [AddCommGroup V] [Module k V] [Module.Finite k V]
  (ρ : Representation k G V) (H : Subgroup G) [Fintype H] (χ : Character k H)

/-- Trace against the projector onto the prescribed character eigenspace. -/
def besselCoefficient (g : G) : k :=
  LinearMap.trace k V (ρ g * characterProjection (ρ.comp H.subtype) χ)

theorem besselCoefficient_one :
    besselCoefficient ρ H χ 1 = (Module.finrank k (characterSpace (ρ.comp H.subtype) χ) : k) := by
  rw [besselCoefficient, map_one, one_mul]
  exact (characterProjection_isProj _ _).trace

omit [Module.Finite k V] [CharZero k] in
/-- The character-average formula for Bessel coefficients. -/
theorem besselCoefficient_sum (g : G) :
    besselCoefficient ρ H χ g = (Fintype.card H : k)⁻¹ *
      ∑ u : H, (χ u : k)⁻¹ * ρ.character (g * u.val) := by
  unfold besselCoefficient characterProjection averagingProjection sumAction
  simp only [mul_smul_comm, Finset.mul_sum, characterTwist,
    MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.inv_apply, Units.val_inv_eq_inv_val,
    MonoidHom.comp_apply, Subgroup.subtype_apply, map_smul, map_sum,
    smul_eq_mul, ← map_mul, Representation.character]

omit [Module.Finite k V] [CharZero k] in
theorem characterProjection_left_action (u : H) :
    ρ u.val * characterProjection (ρ.comp H.subtype) χ =
      (χ u : k) • characterProjection (ρ.comp H.subtype) χ := by
  apply LinearMap.ext
  intro v
  exact (mem_characterSpace (ρ.comp H.subtype) χ _).mp
    (characterProjection_mem (ρ.comp H.subtype) χ v) u

omit [Module.Finite k V] [CharZero k] in
theorem characterProjection_right_action (u : H) :
    characterProjection (ρ.comp H.subtype) χ * ρ u.val =
      (χ u : k) • characterProjection (ρ.comp H.subtype) χ := by
  apply LinearMap.ext
  intro v
  exact characterProjection_action (ρ.comp H.subtype) χ u v

omit [Module.Finite k V] [CharZero k] in
theorem besselCoefficient_left (u : H) (g : G) :
    besselCoefficient ρ H χ (u.val * g) = (χ u : k) * besselCoefficient ρ H χ g := by
  unfold besselCoefficient
  rw [ρ.map_mul, mul_assoc, LinearMap.trace_mul_comm, mul_assoc,
    characterProjection_right_action, mul_smul_comm, map_smul]
  rfl

omit [Module.Finite k V] [CharZero k] in
theorem besselCoefficient_right (u : H) (g : G) :
    besselCoefficient ρ H χ (g * u.val) = (χ u : k) * besselCoefficient ρ H χ g := by
  unfold besselCoefficient
  rw [ρ.map_mul, mul_assoc, characterProjection_left_action, mul_smul_comm, map_smul]
  rfl

omit [Module.Finite k V] [CharZero k] in
theorem besselCoefficient_isBiCharacter : IsBiCharacter χ (besselCoefficient ρ H χ) := by
  intro u v g
  rw [besselCoefficient_right, besselCoefficient_left]
  ring

omit [Module.Finite k V] [CharZero k] in
theorem besselCoefficient_scalar_action (z g : G) (c : k) (hz : ρ z = c • 1) :
    besselCoefficient ρ H χ (z * g) = c * besselCoefficient ρ H χ g := by
  simp only [besselCoefficient, map_mul, hz, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]

omit [CharZero k] in
/-- Contragredience inverts both the argument and the subgroup character. -/
theorem besselCoefficient_dual (g : G) :
    besselCoefficient ρ.dual H χ⁻¹ g = besselCoefficient ρ H χ g⁻¹ := by
  rw [besselCoefficient_sum, besselCoefficient_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.inv H)
    (fun u : H => (χ u : k)⁻¹ * ρ.character (g⁻¹ * u.val))]
  apply Finset.sum_congr rfl
  intro u _
  simp only [Equiv.inv_apply, MonoidHom.inv_apply, map_inv, Units.val_inv_eq_inv_val,
    inv_inv, Representation.char_dual, mul_inv_rev, Subgroup.coe_inv]
  rw [Representation.char_mul_comm]

omit [Module.Finite k V] in
theorem characterFunctional_projection
    (ℓ : Representation.IntertwiningMap (ρ.comp H.subtype) (characterRepresentation χ)) (v : V) :
    ℓ (characterProjection (ρ.comp H.subtype) χ v) = ℓ v := by
  exact congrArg (fun A : Representation.IntertwiningMap (ρ.comp H.subtype)
    (characterRepresentation χ) => A v)
      ((characterFunctionalEquiv (ρ.comp H.subtype) χ).symm_apply_apply ℓ)

/-- The trace definition agrees with the normalized Whittaker matrix coefficient. -/
theorem besselCoefficient_eq_functional
    (ℓ : Representation.IntertwiningMap (ρ.comp H.subtype) (characterRepresentation χ))
    (v : characterSpace (ρ.comp H.subtype) χ) (hv : ℓ v.val = 1)
    (hd : Module.finrank k (characterSpace (ρ.comp H.subtype) χ) = 1) (g : G) :
    besselCoefficient ρ H χ g = ℓ (ρ g v.val) := by
  have hv0 : v ≠ 0 := by intro hz; have h := hv; rw [hz] at h; simp at h
  have hp : characterProjection (ρ.comp H.subtype) χ = ℓ.toLinearMap.smulRight v.val := by
    apply LinearMap.ext
    intro w
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' v hv0).mp hd
      (projectCharacterSpace (ρ.comp H.subtype) χ w)
    have he := congrArg (fun x : characterSpace (ρ.comp H.subtype) χ => ℓ x.val) hc
    change ℓ (c • v.val) = ℓ (characterProjection (ρ.comp H.subtype) χ w) at he
    rw [map_smul, hv, smul_eq_mul, mul_one, characterFunctional_projection] at he
    change characterProjection (ρ.comp H.subtype) χ w = ℓ w • v.val
    rw [← he]
    exact (congrArg Subtype.val hc).symm
  unfold besselCoefficient
  rw [hp]
  have he : ρ g * ℓ.toLinearMap.smulRight v.val = ℓ.toLinearMap.smulRight (ρ g v.val) := by
    apply LinearMap.ext
    intro w
    exact (ρ g).map_smul (ℓ w) v.val
  rw [he, LinearMap.trace_smulRight]
  rfl

omit [Module.Finite k V] [Fintype H] in
/-- A nonzero character functional has a normalized vector in its eigenspace. -/
theorem exists_normalized_characterVector [Finite H]
    (ℓ : Representation.IntertwiningMap (ρ.comp H.subtype) (characterRepresentation χ))
    (hℓ : ℓ ≠ 0) : ∃ v : characterSpace (ρ.comp H.subtype) χ, ℓ v.val = 1 := by
  let := Fintype.ofFinite H
  obtain ⟨w, hw⟩ : ∃ w : V, ℓ w ≠ 0 := by
    by_contra! h
    exact hℓ (Representation.IntertwiningMap.ext (LinearMap.ext h))
  refine ⟨(ℓ w)⁻¹ • projectCharacterSpace (ρ.comp H.subtype) χ w, ?_⟩
  change ℓ ((ℓ w)⁻¹ • characterProjection (ρ.comp H.subtype) χ w) = 1
  rw [map_smul, characterFunctional_projection, smul_eq_mul, inv_mul_cancel₀ hw]

end FiniteGeneralLinear

namespace FiniteGeneralLinear

variable {G V : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  (ρ : Representation ℂ G V) (H : Subgroup G) [Fintype H] (χ : Character ℂ H)

omit [Fintype H] in
theorem character_value_conj (u : H) : star (χ u : ℂ) = (χ u : ℂ)⁻¹ := by
  simpa only [characterRepresentation_character, map_inv, Units.val_inv_eq_inv_val] using
    character_conj (characterRepresentation χ) u

/-- Complex conjugation is contragredience and inversion of the character. -/
theorem besselCoefficient_conj (g : G) :
    star (besselCoefficient ρ H χ g) = besselCoefficient ρ.dual H χ⁻¹ g := by
  simp only [besselCoefficient_sum, star_mul, star_inv₀, star_natCast, star_sum,
    character_value_conj, character_conj, MonoidHom.inv_apply, Units.val_inv_eq_inv_val,
    inv_inv, Representation.char_dual, mul_comm]

end FiniteGeneralLinear
