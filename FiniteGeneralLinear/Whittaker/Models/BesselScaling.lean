module

public import FiniteGeneralLinear.Whittaker.Models.Bessel
public import FiniteGeneralLinear.Whittaker.Models.Scaling
public import FiniteGeneralLinear.FiniteGroup.Bessel.BesselConjugation

/-! # The Bessel function under scaling of the additive character -/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F V : Type*} [Field F] [Finite F] {n : ℕ}
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

omit [Module.Finite ℂ V] in
/-- The diagonal-conjugation formula from the change-of-character exercise.

Reference: Related Bessel covariance: Roditty2010, Chapter 6, §6.1, pp. 38–41; Math738Lectures,
Exercise 7.2.
-/
theorem bessel_scale (π : Representation ℂ (GeneralLinear n F) V)
    (ψ : AddChar F ℂ) (a : Fˣ) (g : GeneralLinear n F) :
    bessel π (ψ.mulShift (a : F)) g =
      bessel π ψ ((scalingDiagonal a)⁻¹ * g * scalingDiagonal a) := by
  let := Fintype.ofFinite (upperUnipotent (F := F) n)
  change besselCoefficient π (upperUnipotent n) (character (ψ.mulShift (a : F))) g = _
  rw [← character_scale]
  exact besselCoefficient_conjugate π (upperUnipotent n) (character ψ)
    (scalingDiagonal a) (diagonalConjugation (fun i => a ^ i.val))
    (fun u => by
      change u.val * scalingDiagonal a =
        scalingDiagonal a * ((scalingDiagonal a)⁻¹ * u.val * scalingDiagonal a)
      group) g

end FiniteGeneralLinear.Whittaker
