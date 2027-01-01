module

public import FiniteGeneralLinear.FiniteGroup.Fourier.AbelianFourier
public import FiniteGeneralLinear.FiniteGroup.Constituents.SubrepresentationFunctors

/-! # Extending an occurring character across commuting roots

A character occurring on part of a finite abelian group extends to an
occurring character of the whole group. This is the simultaneous
eigenvector step for the remaining first-column roots in Carmon's
Theorem 6.16. It preserves the already prescribed root coefficients.

## References

- Related commuting character actions: Carmon2023, §2.1, Definition
2.2 (a subgroup preserving the
  Jacquet character);
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {A B V : Type*} [CommGroup A] [Group B]
  [AddCommGroup V] [Module ℂ V]

/-- A nonzero representation of a finite abelian group has a nonzero character eigenspace. -/
theorem exists_nonzero_characterSpace_multiplicative [Finite A] [Nontrivial V]
    (ρ : Representation ℂ A V) :
    ∃ ω : Character ℂ A, characterSpace ρ ω ≠ ⊥ := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite (Character ℂ A)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  by_contra h
  push Not at h
  apply hv
  rw [← sum_characterProjection_multiplicative ρ v]
  apply Finset.sum_eq_zero
  intro ω _
  have hm := characterProjection_mem ρ ω v
  rwa [h ω, Submodule.mem_bot] at hm

/-- The whole commuting group preserves the character space of a subgroup. -/
def commutingCharacterRestriction (ρ : Representation ℂ A V) (φ : B →* A)
    (χ : Character ℂ B) : Subrepresentation ρ where
  toSubmodule := characterSpace (ρ.comp φ) χ
  apply_mem_toSubmodule a v hv := by
    apply (mem_characterSpace _ _ _).mpr
    intro b
    have hh := (mem_characterSpace _ _ _).mp hv b
    change ρ (φ b) v = (χ b : ℂ) • v at hh
    change ρ (φ b) (ρ a v) = (χ b : ℂ) • ρ a v
    calc
      ρ (φ b) (ρ a v) = ρ a (ρ (φ b) v) := by
        rw [← Module.End.mul_apply, ← map_mul, mul_comm (φ b) a, map_mul,
          Module.End.mul_apply]
      _ = (χ b : ℂ) • ρ a v := by rw [hh, map_smul]

/-- An occurring partial character extends without changing any prescribed value. -/
theorem exists_occurring_character_extension [Finite A]
    (ρ : Representation ℂ A V) (φ : B →* A) (χ : Character ℂ B)
    (hχ : characterSpace (ρ.comp φ) χ ≠ ⊥) :
    ∃ ω : Character ℂ A, ω.comp φ = χ ∧ characterSpace ρ ω ≠ ⊥ := by
  let S := commutingCharacterRestriction ρ φ χ
  let : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hχ
  obtain ⟨ω, hω⟩ := exists_nonzero_characterSpace_multiplicative S.toRepresentation
  let : Nontrivial (characterSpace S.toRepresentation ω) :=
    Submodule.nontrivial_iff_ne_bot.mpr hω
  obtain ⟨w, hw⟩ := exists_ne (0 : characterSpace S.toRepresentation ω)
  have hwV : w.val.val ≠ 0 := by
    intro he
    apply hw
    apply Subtype.ext
    exact Subtype.ext he
  have hwe (a : A) : ρ a w.val.val = (ω a : ℂ) • w.val.val :=
    congrArg Subtype.val ((mem_characterSpace _ _ _).mp w.property a)
  refine ⟨ω, ?_, ?_⟩
  · apply DFunLike.ext
    intro b
    apply Units.ext
    have hh := (mem_characterSpace _ _ _).mp w.val.property b
    change ρ (φ b) w.val.val = (χ b : ℂ) • w.val.val at hh
    exact (smul_left_injective ℂ hwV) ((hwe (φ b)).symm.trans hh)
  · intro hz
    have hm : w.val.val ∈ characterSpace ρ ω := (mem_characterSpace _ _ _).mpr hwe
    rw [hz, Submodule.mem_bot] at hm
    exact hwV hm

end FiniteGeneralLinear
