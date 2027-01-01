module

public import FiniteGeneralLinear.Whittaker.Models.MultiplicityOne
public import FiniteGeneralLinear.Whittaker.Models.MirabolicSupport
public import FiniteGeneralLinear.FiniteGroup.Bessel.CharacterBessel
public import FiniteGeneralLinear.FiniteGroup.Representations.CentralCharacter

/-! # Normalized Bessel functions and their support

## References

- Carmon2023, §4.2, Definitions 4.11 and 4.14; Roditty2010, Chapter
6, §§6.1–6.2, pp. 38–56;
  Math738Lectures, Chapter 6, §“Bessel functions,” and Chapter 7, Proposition 7.21.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F V : Type*} [Field F] [Finite F] {n : ℕ}
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

/-- The Bessel function, canonically defined by the trace of the Whittaker projector. -/
def bessel (π : Representation ℂ (GeneralLinear n F) V) (ψ : AddChar F ℂ)
    (g : GeneralLinear n F) : ℂ := by
  let := Fintype.ofFinite (upperUnipotent (F := F) n)
  exact besselCoefficient π (upperUnipotent n) (character ψ) g

theorem bessel_one_eq_finrank (π : Representation ℂ (GeneralLinear n F) V) (ψ : AddChar F ℂ) :
    bessel π ψ 1 = (Module.finrank ℂ (vectors π ψ) : ℂ) := by
  let := Fintype.ofFinite (upperUnipotent (F := F) n)
  exact besselCoefficient_one π (upperUnipotent n) (character ψ)

theorem bessel_one (π : Representation ℂ (GeneralLinear n F) V)
    [Representation.IsIrreducible π] (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (hπ : IsGeneric π ψ) : bessel π ψ 1 = 1 := by
  rw [bessel_one_eq_finrank, irreducible_generic_whittakerType π ψ hψ hπ, Nat.cast_one]

omit [Module.Finite ℂ V] in
theorem bessel_isBiCharacter (π : Representation ℂ (GeneralLinear n F) V) (ψ : AddChar F ℂ) :
    IsBiCharacter (character ψ) (bessel π ψ) := by
  let := Fintype.ofFinite (upperUnipotent (F := F) n)
  exact besselCoefficient_isBiCharacter π (upperUnipotent n) (character ψ)

/-- The central character on the scalar matrices. -/
def centralCharacter (π : Representation ℂ (GeneralLinear n F) V) [Representation.IsIrreducible π] :
    Character ℂ Fˣ := centralCharacterAlong π (Matrix.GeneralLinearGroup.scalar (Fin n))
      Matrix.GeneralLinearGroup.scalar_commute

theorem bessel_central (π : Representation ℂ (GeneralLinear n F) V)
    [Representation.IsIrreducible π] (ψ : AddChar F ℂ) (z : Fˣ) (g : GeneralLinear n F) :
    bessel π ψ (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) =
      (centralCharacter π z : ℂ) * bessel π ψ g := by
  let := Fintype.ofFinite (upperUnipotent (F := F) n)
  exact besselCoefficient_scalar_action π (upperUnipotent n) (character ψ) _ g _
    (centralCharacterAlong_action π _ Matrix.GeneralLinearGroup.scalar_commute z)

theorem bessel_dual (π : Representation ℂ (GeneralLinear n F) V)
    (ψ : AddChar F ℂ) (g : GeneralLinear n F) : bessel π.dual (-ψ) g = bessel π ψ g⁻¹ := by
  let := Fintype.ofFinite (upperUnipotent (F := F) n)
  change besselCoefficient π.dual _ (character (-ψ)) g =
    besselCoefficient π _ (character ψ) g⁻¹
  rw [character_neg, besselCoefficient_dual]

theorem bessel_conj (π : Representation ℂ (GeneralLinear n F) V)
    (ψ : AddChar F ℂ) (g : GeneralLinear n F) : star (bessel π ψ g) = bessel π.dual (-ψ) g := by
  let := Fintype.ofFinite (upperUnipotent (F := F) n)
  change star (besselCoefficient π _ (character ψ) g) =
    besselCoefficient π.dual _ (character (-ψ)) g
  rw [character_neg, besselCoefficient_conj]

/-- The canonical trace definition is the normalized matrix coefficient in any model. -/
theorem bessel_eq_modelMap (π : Representation ℂ (GeneralLinear n F) V)
    [Representation.IsIrreducible π] (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (ℓ : functionals π ψ) (v : vectors π ψ) (hv : ℓ v.val = 1) :
    bessel π ψ = (modelMap π ψ ℓ v.val).val := by
  let := Fintype.ofFinite (upperUnipotent (F := F) n)
  have hℓ : ℓ ≠ 0 := by intro h; rw [h] at hv; exact zero_ne_one hv
  have hg : IsGeneric π ψ := (isGeneric_iff_functional π ψ).mpr ⟨ℓ, hℓ⟩
  funext g
  exact besselCoefficient_eq_functional π (upperUnipotent n) (character ψ) ℓ v hv
    (irreducible_generic_whittakerType π ψ hψ hg) g

/-- The Bessel function lies in every realization attached to a nonzero functional. -/
theorem bessel_mem_model (π : Representation ℂ (GeneralLinear n F) V)
    [Representation.IsIrreducible π] (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (ℓ : functionals π ψ) (hℓ : ℓ ≠ 0) :
    ∃ W : (model π ψ ℓ).toSubmodule, W.val.val = bessel π ψ := by
  let := Fintype.ofFinite (upperUnipotent (F := F) n)
  obtain ⟨v, hv⟩ := exists_normalized_characterVector π (upperUnipotent n) (character ψ) ℓ hℓ
  exact ⟨⟨modelMap π ψ ℓ v.val, ⟨v.val, rfl⟩⟩, (bessel_eq_modelMap π ψ hψ ℓ v hv).symm⟩

/-- The Bessel function is the unique normalized Whittaker vector in its model. -/
theorem bessel_unique (π : Representation ℂ (GeneralLinear n F) V)
    [Representation.IsIrreducible π] (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (ℓ : functionals π ψ) (hℓ : ℓ ≠ 0)
    (W : InducedSpace (upperUnipotent n) (characterRepresentation (character ψ)))
    (hW : W ∈ (model π ψ ℓ).toSubmodule) (hu : W ∈ vectors (gelfandGraev ψ) ψ)
    (hone : W.val 1 = 1) : W.val = bessel π ψ := by
  obtain ⟨v, hv⟩ := hW
  change modelMap π ψ ℓ v = W at hv
  have heig : v ∈ vectors π ψ := by
    apply (mem_vectors π ψ v).mpr
    intro u
    apply modelMap_injective π ψ hℓ
    rw [(modelMap π ψ ℓ).isIntertwining, map_smul, hv]
    exact (mem_vectors (gelfandGraev ψ) ψ W).mp hu u
  have hnorm : ℓ v = 1 := by
    have h := congrArg (fun f => f.val 1) hv
    simpa only [modelMap_apply, map_one, Module.End.one_apply, hone] using h
  exact (congrArg Subtype.val hv).symm.trans (bessel_eq_modelMap π ψ hψ ℓ ⟨v, heig⟩ hnorm).symm

/-- Duality preserves the dimension of Whittaker vectors when the character is inverted. -/
theorem finrank_vectors_dual (π : Representation ℂ (GeneralLinear n F) V) (ψ : AddChar F ℂ) :
    Module.finrank ℂ (vectors π.dual (-ψ)) = Module.finrank ℂ (vectors π ψ) := by
  apply Nat.cast_injective (R := ℂ)
  rw [← bessel_one_eq_finrank, ← bessel_one_eq_finrank, bessel_dual, inv_one]

theorem isGeneric_dual_iff (π : Representation ℂ (GeneralLinear n F) V) (ψ : AddChar F ℂ) :
    IsGeneric π.dual (-ψ) ↔ IsGeneric π ψ := by
  change vectors π.dual (-ψ) ≠ ⊥ ↔ vectors π ψ ≠ ⊥
  rw [← Submodule.nontrivial_iff_ne_bot, ← Submodule.nontrivial_iff_ne_bot,
    ← Module.finrank_pos_iff (R := ℂ), ← Module.finrank_pos_iff (R := ℂ), finrank_vectors_dual]

omit [Module.Finite ℂ V] in
/-- On a nonzero supported monomial, consecutive ascending positions have equal weights. -/
theorem bessel_monomial_support (π : Representation ℂ (GeneralLinear n F) V)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) (w : Equiv.Perm (Fin n)) (d : Fin n → Fˣ)
    (h : bessel π ψ (monomial w d) ≠ 0) :
    ∀ i j : Fin n, i.val + 1 = j.val → w i < w j →
      (w i).val + 1 = (w j).val ∧ d i = d j :=
  supported_monomial_ascents ψ hψ _ (bessel_isBiCharacter π ψ) w d h

omit [Module.Finite ℂ V] in
/-- On the mirabolic, the Bessel function is supported on the upper unipotent subgroup. -/
theorem bessel_mirabolic_support (π : Representation ℂ (GeneralLinear (n + 1) F) V)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) (g : GeneralLinear (n + 1) F)
    (hg : g ∈ mirabolic n) (hn : bessel π ψ g ≠ 0) : g ∈ upperUnipotent (n + 1) :=
  biCharacter_mirabolic_support ψ hψ _ (bessel_isBiCharacter π ψ) g hg hn

/-- The value on `Uₙ` is exactly its defining character. -/
theorem bessel_unipotent (π : Representation ℂ (GeneralLinear n F) V)
    [Representation.IsIrreducible π] (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (hπ : IsGeneric π ψ) (u : upperUnipotent n) : bessel π ψ u.val = (character ψ u : ℂ) := by
  have h := (bessel_isBiCharacter π ψ).left u 1
  simpa only [mul_one, bessel_one π ψ hψ hπ] using h

end FiniteGeneralLinear.Whittaker
