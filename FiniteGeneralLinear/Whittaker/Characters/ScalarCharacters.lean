module

public import FiniteGeneralLinear.Whittaker.Characters.Roots
public import FiniteGeneralLinear.FiniteGroup.Fourier.AbelianFourier

/-! # Coefficients of characters of one root over the finite field

For a fixed nontrivial `ψ`, every additive character has the unique form
`t ↦ ψ (β * t)`. This is the coefficient `β` used in Carmon's
root-filling
argument.

## References

- Related scalar twists of Whittaker characters: Carmon2023, §4.1.1;
Math738Lectures, Exercise 7.2.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F : Type*} [Field F]

theorem scalarCharacter_injective (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) :
    Function.Injective ψ.mulShift := by
  intro a b hab
  exact addChar_scalar_injective ψ hψ (fun t => DFunLike.congr_fun hab t)

/-- All characters of the one-dimensional additive root, with their actual coefficient. -/
def scalarCharacterEquiv [Finite F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) :
    F ≃ AddChar F ℂ := by
  classical
  let := Fintype.ofFinite F
  exact Equiv.ofBijective ψ.mulShift
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨scalarCharacter_injective ψ hψ, AddChar.card_eq.symm⟩)

@[simp] theorem scalarCharacterEquiv_apply [Finite F]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) (β t : F) :
    scalarCharacterEquiv ψ hψ β t = ψ (β * t) := rfl

@[simp] theorem scalarCharacterEquiv_zero [Finite F]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) : scalarCharacterEquiv ψ hψ 0 = 0 := by
  ext t
  simp only [scalarCharacterEquiv_apply, zero_mul, AddChar.map_zero_eq_one,
    AddChar.zero_apply]

theorem exists_scalarCharacter [Finite F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (α : AddChar F ℂ) : ∃! β : F, ψ.mulShift β = α :=
  (scalarCharacterEquiv ψ hψ).bijective.existsUnique α

end FiniteGeneralLinear.Whittaker
