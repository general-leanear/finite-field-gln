module

public import FiniteGeneralLinear.Whittaker.Characters.ScalarCharacters
public import FiniteGeneralLinear.FiniteGroup.Fourier.VectorFourier

/-! # Coefficient vectors of characters on a finite column

This is the arbitrary finite coordinate version of `rowCharacterEquiv`.
It applies directly to the head coordinates in Theorem 6.16, without
choosing an enumeration of those coordinates.

## References

- Related extension of characters on the unipotent radical:
Carmon2023, §4.1.1; Math738Lectures,
  Chapter 6, Whittaker-vector construction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F I : Type*} [Field F] [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem dotProductCharacter_injective (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) :
    Function.Injective (dotProductCharacter (I := I) ψ) := by
  classical
  intro x y he
  funext i
  apply addChar_scalar_injective ψ hψ
  intro t
  have hh := DFunLike.congr_fun he (Pi.single i t)
  simpa [dotProductCharacter_apply, dotProduct, Pi.single_apply] using hh

/-- Every character of the column has a unique coefficient vector. -/
def dotProductCharacterEquiv [Finite F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) :
    (I → F) ≃ AddChar (I → F) ℂ := by
  classical
  let := Fintype.ofFinite F
  exact Equiv.ofBijective (dotProductCharacter ψ)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨dotProductCharacter_injective ψ hψ, AddChar.card_eq.symm⟩)

@[simp] theorem dotProductCharacterEquiv_apply [Finite F]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) (x y : I → F) :
    dotProductCharacterEquiv ψ hψ x y = ψ (dotProduct x y) := rfl

theorem dotProductCharacter_single (ψ : AddChar F ℂ) (x : I → F) (i : I) (t : F) :
    dotProductCharacter ψ x (Pi.single i t) = ψ (x i * t) := by
  simp [dotProductCharacter_apply, dotProduct, Pi.single_apply]

end FiniteGeneralLinear.Whittaker
