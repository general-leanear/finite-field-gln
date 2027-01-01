module

public import FiniteGeneralLinear.FiniteGroup.Characters.RegularCharacter
public import FiniteGeneralLinear.FiniteGroup.Bessel.CharacterBessel

/-! # Fourier expansion in Bessel coefficients for a multiplicity-free character

## References

- Roditty2010, Chapter 6, §§6.1–6.2, pp. 38–56; Math738Lectures, Propositions 7.21 and 7.22.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [Group G] [Fintype G]
  [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- Fourier inversion using the characters of all irreducible representations. -/
theorem character_fourier_inversion (f : G → k) (g : G) :
    f g = (Nat.card G : k)⁻¹ * ∑ τ : IrreducibleCharacter k G,
      (τ.dimension : k) * ∑ x : G, f x * τ.val (x⁻¹ * g) := by
  classical
  symm
  have he : (∑ τ : IrreducibleCharacter k G,
      (τ.dimension : k) * ∑ x : G, f x * τ.val (x⁻¹ * g)) =
      ∑ x : G, f x * ∑ τ : IrreducibleCharacter k G,
        (τ.dimension : k) * τ.val (x⁻¹ * g) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro τ _
    ring
  rw [he]
  simp_rw [character_fourier_delta]
  have hc : (Nat.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  simp only [inv_mul_eq_one, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  field_simp

variable (ρ : Representation k G V) (H : Subgroup G) [Fintype H] (χ : Character k H)

omit [IsAlgClosed k] [Module.Finite k V] in
/-- Right character covariance allows insertion of the character projector in Fourier inversion. -/
theorem sum_character_eq_bessel (f : G → k)
    (hf : ∀ u : H, ∀ x, f (x * u.val) = (χ u : k) * f x) (g : G) :
    (∑ x : G, f x * ρ.character (x⁻¹ * g)) =
      ∑ x : G, f x * besselCoefficient ρ H χ (x⁻¹ * g) := by
  classical
  have hs (u : H) :
      (∑ x : G, f x * ρ.character (x⁻¹ * g * u.val)) =
      (χ u : k) * ∑ x : G, f x * ρ.character (x⁻¹ * g) := by
    calc
      _ = ∑ x : G, f (x * u.val) * ρ.character ((x * u.val)⁻¹ * g * u.val) :=
        (Equiv.sum_comp (Equiv.mulRight u.val) _).symm
      _ = _ := by
        simp only [hf, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        have ht : ρ.character ((x * u.val)⁻¹ * g * u.val) = ρ.character (x⁻¹ * g) := by
          rw [Representation.char_mul_comm]
          simp [mul_inv_rev, mul_assoc]
        rw [ht]
        ring
  symm
  calc
    _ = (Fintype.card H : k)⁻¹ * ∑ u : H, (χ u : k)⁻¹ *
        ∑ x : G, f x * ρ.character (x⁻¹ * g * u.val) := by
      simp only [besselCoefficient_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = ∑ x : G, f x * ρ.character (x⁻¹ * g) := by
      simp_rw [hs, ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), one_mul]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

omit [IsAlgClosed k] [Fintype G] [Module.Finite k V] [Fintype ↥H] in
/-- A character functional on a one-dimensional character space is determined
at a normalized vector.
-/
theorem characterFunctional_eq_mul [Finite ↥H]
    (hd : Module.finrank k (characterSpace (ρ.comp H.subtype) χ) = 1)
    (ℓ L : Representation.IntertwiningMap (ρ.comp H.subtype) (characterRepresentation χ))
    (v : characterSpace (ρ.comp H.subtype) χ) (hv : ℓ v.val = 1) (w : V) :
    L w = L v.val * ℓ w := by
  classical
  let := Fintype.ofFinite (↥H)
  have hv0 : v ≠ 0 := by intro he; rw [he] at hv; simp at hv
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' v hv0).mp hd
    (projectCharacterSpace (ρ.comp H.subtype) χ w)
  have he := congrArg (fun z : characterSpace (ρ.comp H.subtype) χ => ℓ z.val) hc
  change ℓ (c • v.val) = ℓ (characterProjection (ρ.comp H.subtype) χ w) at he
  rw [map_smul, hv, smul_eq_mul, mul_one, characterFunctional_projection] at he
  have hL := congrArg (fun z : characterSpace (ρ.comp H.subtype) χ => L z.val) hc
  change L (c • v.val) = L (characterProjection (ρ.comp H.subtype) χ w) at hL
  rw [map_smul, smul_eq_mul, characterFunctional_projection, he, mul_comm] at hL
  exact hL.symm

omit [IsAlgClosed k] in
/-- The Fourier operator of a left character function has rank at most one on a character line. -/
theorem sum_bessel_rank_one
    (hd : Module.finrank k (characterSpace (ρ.comp H.subtype) χ) = 1)
    (f : G → k) (hf : ∀ u : H, ∀ x, f (u.val * x) = (χ u : k) * f x) (g : G) :
    (∑ x : G, f x * besselCoefficient ρ H χ (x⁻¹ * g)) =
      (∑ x : G, f x * besselCoefficient ρ H χ x⁻¹) * besselCoefficient ρ H χ g := by
  classical
  let e : characterSpace (ρ.comp H.subtype) χ ≃ₗ[k] k :=
    LinearEquiv.ofFinrankEq (R := k) _ _ (by simpa using hd)
  let ℓ := (characterFunctionalEquiv (ρ.comp H.subtype) χ).symm e.toLinearMap
  let v : characterSpace (ρ.comp H.subtype) χ := e.symm 1
  have hv : ℓ v.val = 1 := by
    change e (projectCharacterSpace (ρ.comp H.subtype) χ v.val) = 1
    rw [projectCharacterSpace_of_mem]
    exact e.apply_symm_apply 1
  let A : Module.Dual k V := ∑ x : G, f x • ℓ.toLinearMap.comp (ρ x⁻¹)
  have hA (w : V) : A w = ∑ x : G, f x * ℓ (ρ x⁻¹ w) := by
    simp [A]
  let L : Representation.IntertwiningMap (ρ.comp H.subtype) (characterRepresentation χ) := {
    toLinearMap := A
    isIntertwining' u := by
      apply LinearMap.ext
      intro w
      change A (ρ u.val w) = (χ u : k) * A w
      rw [hA, hA]
      simp only [← Module.End.mul_apply, ← map_mul]
      calc
        _ = ∑ x : G, f (u.val * x) * ℓ (ρ ((u.val * x)⁻¹ * u.val) w) :=
          (Equiv.sum_comp (Equiv.mulLeft u.val) _).symm
        _ = _ := by
          simp only [hf, mul_inv_rev, Finset.mul_sum, mul_assoc,
            inv_mul_cancel, mul_one] }
  have he := characterFunctional_eq_mul ρ H χ hd ℓ L v hv (ρ g v.val)
  change A (ρ g v.val) = A v.val * ℓ (ρ g v.val) at he
  simp only [hA, ← Module.End.mul_apply, ← map_mul] at he
  simpa only [besselCoefficient_eq_functional ρ H χ ℓ v hv hd] using he

omit [IsAlgClosed k] [Fintype G] in
/-- A zero character space has an identically zero Bessel coefficient. -/
theorem besselCoefficient_eq_zero_of_finrank_zero
    (hd : Module.finrank k (characterSpace (ρ.comp H.subtype) χ) = 0) (g : G) :
    besselCoefficient ρ H χ g = 0 := by
  let : Subsingleton (characterSpace (ρ.comp H.subtype) χ) :=
    (Module.finrank_zero_iff (R := k)).mp hd
  have hp : characterProjection (ρ.comp H.subtype) χ = 0 := by
    apply LinearMap.ext
    intro w
    exact congrArg Subtype.val
      (Subsingleton.elim (projectCharacterSpace (ρ.comp H.subtype) χ w) 0)
  simp [besselCoefficient, hp]

omit [IsAlgClosed k] in
/-- Convolution with the Bessel coefficient factors through its character space when that space
has dimension at most one. -/
theorem sum_bessel_rank_le_one
    (hd : Module.finrank k (characterSpace (ρ.comp H.subtype) χ) ≤ 1)
    (f : G → k) (hf : ∀ u : H, ∀ x, f (u.val * x) = (χ u : k) * f x) (g : G) :
    (∑ x : G, f x * besselCoefficient ρ H χ (x⁻¹ * g)) =
      (∑ x : G, f x * besselCoefficient ρ H χ x⁻¹) * besselCoefficient ρ H χ g := by
  by_cases he : Module.finrank k (characterSpace (ρ.comp H.subtype) χ) = 1
  · exact sum_bessel_rank_one ρ H χ he f hf g
  · have hz : Module.finrank k (characterSpace (ρ.comp H.subtype) χ) = 0 := by omega
    simp [besselCoefficient_eq_zero_of_finrank_zero ρ H χ hz]

omit ρ in
/-- Bessel coefficients give the complete expansion of every bi-character function. -/
theorem biCharacter_bessel_expansion
    (hm : ∀ τ : IrreducibleCharacter k G,
      Module.finrank k (characterSpace (τ.representation.comp H.subtype) χ) ≤ 1)
    (f : G → k) (hf : IsBiCharacter χ f) (g : G) :
    f g = (Nat.card G : k)⁻¹ * ∑ τ : IrreducibleCharacter k G,
      (τ.dimension : k) * (∑ x : G, f x * besselCoefficient τ.representation H χ x⁻¹) *
        besselCoefficient τ.representation H χ g := by
  rw [character_fourier_inversion f g]
  congr 1
  apply Finset.sum_congr rfl
  intro τ _
  rw [← τ.representation_character, sum_character_eq_bessel _ H χ f hf.right,
    sum_bessel_rank_le_one _ H χ (hm τ) f hf.left, mul_assoc]

omit [IsAlgClosed k] [Module.Finite k V] in
/-- At the identity, left covariance alone suffices to insert the character projector. -/
theorem sum_character_eq_bessel_at_one (f : G → k)
    (hf : ∀ u : H, ∀ x, f (u.val * x) = (χ u : k) * f x) :
    (∑ x : G, f x * ρ.character x⁻¹) =
      ∑ x : G, f x * besselCoefficient ρ H χ x⁻¹ := by
  classical
  have hs (u : H) :
      (∑ x : G, f x * ρ.character (x⁻¹ * u.val)) =
      (χ u : k) * ∑ x : G, f x * ρ.character x⁻¹ := by
    calc
      _ = ∑ x : G, f (u.val * x) * ρ.character ((u.val * x)⁻¹ * u.val) :=
        (Equiv.sum_comp (Equiv.mulLeft u.val) _).symm
      _ = _ := by
        simp only [hf, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, Finset.mul_sum]
  symm
  calc
    _ = (Fintype.card H : k)⁻¹ * ∑ u : H, (χ u : k)⁻¹ *
        ∑ x : G, f x * ρ.character (x⁻¹ * u.val) := by
      simp only [besselCoefficient_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = ∑ x : G, f x * ρ.character x⁻¹ := by
      simp_rw [hs, ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), one_mul]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

omit ρ in
/-- The identity value of a left character function is determined by its Bessel pairings. -/
theorem leftCharacter_bessel_expansion_one (f : G → k)
    (hf : ∀ u : H, ∀ x, f (u.val * x) = (χ u : k) * f x) :
    f 1 = (Nat.card G : k)⁻¹ * ∑ τ : IrreducibleCharacter k G,
      (τ.dimension : k) * ∑ x : G, f x * besselCoefficient τ.representation H χ x⁻¹ := by
  rw [character_fourier_inversion f 1]
  simp only [mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro τ _
  rw [← τ.representation_character, sum_character_eq_bessel_at_one _ H χ f hf]

end FiniteGeneralLinear
