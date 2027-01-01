module

public import FiniteGeneralLinear.FiniteGroup.Bessel.CharacterBessel
public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterConjugation

/-! # Bessel coefficients under character-preserving normalizers

## References

- Related Bessel normalization: Roditty2010, Chapter 6, §6.1, pp. 38–41; Math738Lectures, Chapter
  6, §“Bessel functions,” and Chapter 7, Proposition 7.21.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V : Type*} [Field k] [CharZero k] [Group G]
  [AddCommGroup V] [Module k V] [Module.Finite k V]
  (ρ : Representation k G V) (H : Subgroup G) [Fintype H] (χ : Character k H)

omit [Module.Finite k V] [CharZero k] in
/-- The trace definition is invariant under every element normalizing the
subgroup and preserving its character. Multiplicity one is unnecessary.
-/
theorem besselCoefficient_normalizer (g x : G) (e : H ≃* H)
    (he : ∀ u : H, (e u).val = g * u.val * g⁻¹)
    (hχ : ∀ u : H, χ (e u) = χ u) :
    besselCoefficient ρ H χ (g * x * g⁻¹) = besselCoefficient ρ H χ x := by
  rw [besselCoefficient_sum, besselCoefficient_sum]
  congr 1
  rw [← Equiv.sum_comp e.toEquiv]
  apply Finset.sum_congr rfl
  intro u _
  change (χ (e u) : k)⁻¹ * ρ.character ((g * x * g⁻¹) * (e u).val) = _
  rw [hχ, he, show (g * x * g⁻¹) * (g * u.val * g⁻¹) = g * (x * u.val) * g⁻¹ by group,
    Representation.char_conj]

/-- A normalizer acts on a character eigenline through its own normalized
Bessel coefficient. This gives right covariance on the whole representation.
-/
theorem besselCoefficient_normalizer_right (g x : G) (e : H ≃* H)
    (he : ∀ u : H, (e u).val = g * u.val * g⁻¹)
    (hχ : ∀ u : H, χ (e u) = χ u)
    (hd : Module.finrank k (characterSpace (ρ.comp H.subtype) χ) = 1) :
    besselCoefficient ρ H χ (x * g) =
      besselCoefficient ρ H χ g * besselCoefficient ρ H χ x := by
  have hdim : Module.finrank k
      (Representation.IntertwiningMap (ρ.comp H.subtype) (characterRepresentation χ)) = 1 :=
    (finrank_characterFunctionals _ _).trans hd
  obtain ⟨ℓ, hℓ⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k)).mp
    (hdim.symm ▸ Nat.zero_lt_one)
  obtain ⟨v, hv⟩ := exists_normalized_characterVector ρ H χ ℓ hℓ
  have hv0 : v ≠ 0 := by
    intro hz
    have hh := hv
    rw [hz] at hh
    exact (zero_ne_one : (0 : k) ≠ 1) (by simp_all)
  have hgv : ρ g v.val ∈ characterSpace (ρ.comp H.subtype) χ := by
    apply (mem_characterSpace _ _ _).mpr
    intro u
    have hrel : u.val * g = g * (e.symm u).val := by
      have hh := he (e.symm u)
      rw [e.apply_symm_apply] at hh
      rw [hh]
      group
    change ρ u.val (ρ g v.val) = (χ u : k) • ρ g v.val
    rw [← Module.End.mul_apply, ← ρ.map_mul, hrel, ρ.map_mul, Module.End.mul_apply]
    have hh := (mem_characterSpace _ _ _).mp v.property (e.symm u)
    change ρ (e.symm u).val v.val = (χ (e.symm u) : k) • v.val at hh
    rw [hh, map_smul]
    have hc := hχ (e.symm u)
    simpa only [e.apply_symm_apply] using congrArg (fun z : kˣ => (z : k) • ρ g v.val) hc.symm
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' v hv0).mp hd ⟨ρ g v.val, hgv⟩
  have hav : a • v.val = ρ g v.val := congrArg Subtype.val ha
  have hg : besselCoefficient ρ H χ g = a := by
    rw [besselCoefficient_eq_functional ρ H χ ℓ v hv hd g, ← hav, map_smul, hv,
      smul_eq_mul, mul_one]
  rw [besselCoefficient_eq_functional ρ H χ ℓ v hv hd (x * g), ρ.map_mul,
    Module.End.mul_apply, ← hav, map_smul, map_smul, smul_eq_mul, ← hg,
    ← besselCoefficient_eq_functional ρ H χ ℓ v hv hd x]

/-- Left translation by a character-preserving normalizer element multiplies the Bessel
coefficient by its value on that element. -/
theorem besselCoefficient_normalizer_left (g x : G) (e : H ≃* H)
    (he : ∀ u : H, (e u).val = g * u.val * g⁻¹)
    (hχ : ∀ u : H, χ (e u) = χ u)
    (hd : Module.finrank k (characterSpace (ρ.comp H.subtype) χ) = 1) :
    besselCoefficient ρ H χ (g * x) =
      besselCoefficient ρ H χ g * besselCoefficient ρ H χ x := by
  have hh := besselCoefficient_normalizer ρ H χ g (x * g) e he hχ
  simp only [mul_assoc, mul_inv_cancel, mul_one] at hh
  exact hh.trans (besselCoefficient_normalizer_right ρ H χ g x e he hχ hd)

end FiniteGeneralLinear
