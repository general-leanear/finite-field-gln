module

public import FiniteGeneralLinear.FiniteGroup.Bessel.CharacterBessel

/-! # Bessel coefficients depend only on the representation character

## References

- Related Bessel-function uniqueness: Roditty2010, Chapter 6, §6.1, pp. 38–41; Math738Lectures,
  Chapter 6, Lemma 6.3 and Chapter 7, Proposition 7.21.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {K G V W : Type*} [Field K] [CharZero K] [Group G]
  [AddCommGroup V] [Module K V] [Module.Finite K V]
  [AddCommGroup W] [Module K W] [Module.Finite K W]

omit [Module.Finite K V] [Module.Finite K W] [CharZero K] in
theorem besselCoefficient_character_congr
    (ρ : Representation K G V) (σ : Representation K G W)
    (he : ρ.character = σ.character) (H : Subgroup G) [Fintype H]
    (χ : Character K H) (g : G) :
    besselCoefficient ρ H χ g = besselCoefficient σ H χ g := by
  rw [besselCoefficient_sum, besselCoefficient_sum, he]

omit [Module.Finite K V] [Module.Finite K W] [CharZero K] in
theorem besselCoefficient_equiv
    {ρ : Representation K G V} {σ : Representation K G W} (e : ρ.Equiv σ)
    (H : Subgroup G) [Fintype H] (χ : Character K H) (g : G) :
    besselCoefficient ρ H χ g = besselCoefficient σ H χ g :=
  besselCoefficient_character_congr ρ σ (Representation.char_iso e) H χ g

end FiniteGeneralLinear
