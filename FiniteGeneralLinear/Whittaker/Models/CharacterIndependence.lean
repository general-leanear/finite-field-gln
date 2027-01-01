module

public import FiniteGeneralLinear.Whittaker.Characters.ScalarCharacters
public import FiniteGeneralLinear.Whittaker.Models.Scaling

/-! # Genericity is independent of the nontrivial additive character

Every nontrivial additive character of the finite field is a nonzero
scalar shift of any fixed one. The explicit scaling diagonal therefore
transports the Whittaker spaces. A chosen nontrivial character is used
only to make character-independent constituent definitions.

## References

- Related Whittaker-character independence: Carmon2023, §§4.1–4.1.1
(root subgroups and extension
  of radical characters); Math738Lectures, Chapter 6, §“Whittaker models.”
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F : Type*} [Field F] [Finite F]

theorem exists_nontrivial_addChar : ∃ ψ : AddChar F ℂ, ψ ≠ 0 := by
  obtain ⟨ψ, hψ⟩ := (AddChar.exists_apply_ne_zero (a := (1 : F))).mpr one_ne_zero
  exact ⟨ψ, fun he => hψ (he ▸ AddChar.zero_apply 1)⟩

/-- A fixed nontrivial complex additive character of the finite field; see
`chosenNontrivialAddChar_ne_zero`. -/
def chosenNontrivialAddChar (F : Type*) [Field F] [Finite F] : AddChar F ℂ :=
  Classical.choose (exists_nontrivial_addChar (F := F))

theorem chosenNontrivialAddChar_ne_zero : chosenNontrivialAddChar F ≠ 0 :=
  Classical.choose_spec (exists_nontrivial_addChar (F := F))

theorem exists_unit_mulShift (ψ α : AddChar F ℂ) (hψ : ψ ≠ 0) (hα : α ≠ 0) :
    ∃ a : Fˣ, ψ.mulShift (a : F) = α := by
  obtain ⟨a, ha, _⟩ := exists_scalarCharacter ψ hψ α
  have ha0 : a ≠ 0 := by
    intro hz
    apply hα
    rw [← ha, hz]
    ext t
    simp
  exact ⟨Units.mk0 a ha0, ha⟩

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}

theorem isGeneric_character_iff (π : Representation ℂ (GeneralLinear n F) V)
    (ψ α : AddChar F ℂ) (hψ : ψ ≠ 0) (hα : α ≠ 0) :
    IsGeneric π ψ ↔ IsGeneric π α := by
  obtain ⟨a, ha⟩ := exists_unit_mulShift ψ α hψ hα
  rw [← ha]
  exact isGeneric_scale_iff π ψ a

theorem isWhittakerType_character_iff (π : Representation ℂ (GeneralLinear n F) V)
    (ψ α : AddChar F ℂ) (hψ : ψ ≠ 0) (hα : α ≠ 0) :
    IsWhittakerType π ψ ↔ IsWhittakerType π α := by
  obtain ⟨a, ha⟩ := exists_unit_mulShift ψ α hψ hα
  rw [← ha]
  exact isWhittakerType_scale_iff π ψ a

end FiniteGeneralLinear.Whittaker
