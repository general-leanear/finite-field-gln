module

public import FiniteGeneralLinear.FiniteGroup.Bessel.BesselNormalizer
public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterLineEvaluation

/-! # The action of a normalizer on a character functional

When a character occurs once, a character-preserving normalizer acts on
its functional by the normalized Bessel coefficient.

## References

- Related character stabilizer action: Carmon2023, §2.1, Theorems
2.5–2.7; Math738Lectures,
  Chapter 2, “Harmonic analysis for finite groups.”
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V : Type*} [Field k] [CharZero k] [Group G]
  [AddCommGroup V] [Module k V] [Module.Finite k V]
  (ρ : Representation k G V) (H : Subgroup G) [Fintype H] (χ : Character k H)

theorem characterFunctional_normalizer
    (hd : Module.finrank k (characterSpace (ρ.comp H.subtype) χ) = 1)
    (ℓ : Representation.IntertwiningMap (ρ.comp H.subtype) (characterRepresentation χ))
    (g : G) (e : H ≃* H)
    (he : ∀ u : H, (e u).val = g * u.val * g⁻¹)
    (hχ : ∀ u : H, χ (e u) = χ u) (v : V) :
    ℓ (ρ g v) = besselCoefficient ρ H χ g * ℓ v := by
  by_cases hℓ : ℓ = 0
  · simp [hℓ]
  let m : Representation.IntertwiningMap
      (ρ.comp H.subtype) (characterRepresentation χ) := {
    toLinearMap := ℓ.toLinearMap.comp (ρ g)
    isIntertwining' u := by
      ext w
      change ℓ (ρ g (ρ u.val w)) = (χ u : k) * ℓ (ρ g w)
      have hm : g * u.val = (e u).val * g := by rw [he]; group
      rw [← Module.End.mul_apply, ← map_mul, hm, map_mul, Module.End.mul_apply]
      have hu := Representation.IntertwiningMap.isIntertwining _ _ ℓ (e u) (ρ g w)
      change ℓ (ρ (e u).val (ρ g w)) = (χ (e u) : k) * ℓ (ρ g w) at hu
      simpa only [hχ] using hu }
  have hdim : Module.finrank k
      (Representation.IntertwiningMap (ρ.comp H.subtype) (characterRepresentation χ)) = 1 :=
    (finrank_characterFunctionals _ _).trans hd
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' ℓ hℓ).mp hdim m
  obtain ⟨w, hw⟩ := exists_normalized_characterVector ρ H χ ℓ hℓ
  have hg : besselCoefficient ρ H χ g = a := by
    rw [besselCoefficient_eq_functional ρ H χ ℓ w hw hd g]
    change m w.val = a
    rw [← ha]
    change a * ℓ w.val = a
    rw [hw, mul_one]
  change m v = _
  rw [← ha, hg]
  rfl

theorem characterVector_normalizer
    (hd : Module.finrank k (characterSpace (ρ.comp H.subtype) χ) = 1)
    (g : G) (e : H ≃* H)
    (he : ∀ u : H, (e u).val = g * u.val * g⁻¹)
    (hχ : ∀ u : H, χ (e u) = χ u)
    (v : characterSpace (ρ.comp H.subtype) χ) :
    ρ g v.val = besselCoefficient ρ H χ g • v.val := by
  by_cases hv : v = 0
  · simp [hv]
  have hgv : ρ g v.val ∈ characterSpace (ρ.comp H.subtype) χ := by
    apply (mem_characterSpace _ _ _).mpr
    intro u
    have hm : u.val * g = g * (e.symm u).val := by
      have hu := he (e.symm u)
      rw [e.apply_symm_apply] at hu
      rw [hu]
      group
    change ρ u.val (ρ g v.val) = (χ u : k) • ρ g v.val
    rw [← Module.End.mul_apply, ← map_mul, hm, map_mul, Module.End.mul_apply]
    have hu := (mem_characterSpace _ _ _).mp v.property (e.symm u)
    change ρ (e.symm u).val v.val = (χ (e.symm u) : k) • v.val at hu
    rw [hu, map_smul]
    have hc := hχ (e.symm u)
    rw [e.apply_symm_apply] at hc
    rw [hc]
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp hd ⟨ρ g v.val, hgv⟩
  have hav : a • v.val = ρ g v.val := congrArg Subtype.val ha
  have hv0 : v.val ≠ 0 := fun hz => hv (Subtype.ext hz)
  rw [besselCoefficient_eq_of_eigenvector ρ H χ hd v.val v.property hv0 g a hav.symm]
  exact hav.symm

end FiniteGeneralLinear
