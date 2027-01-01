module

public import FiniteGeneralLinear.Whittaker.Models.Scaling
public import FiniteGeneralLinear.Whittaker.Models.MultiplicityOne

/-! # Changing the additive character in a Whittaker model

## References

- Math738Lectures, Exercise 7.2; Roditty2010, §2.4, pp. 9–12.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F V : Type*} [Field F] {n : ℕ} [AddCommGroup V] [Module ℂ V]

/-- Left translation by the inverse scaling diagonal on Whittaker functionals. -/
def scaleFunctional (π : Representation ℂ (GeneralLinear n F) V)
    (ψ : AddChar F ℂ) (a : Fˣ) (ℓ : functionals π ψ) :
    functionals π (ψ.mulShift (a : F)) where
  toLinearMap := ℓ.toLinearMap.comp (π (scalingDiagonal a)⁻¹)
  isIntertwining' u := by
    apply LinearMap.ext
    intro v
    let u' := diagonalConjugation (fun i => a ^ i.val) u
    have he : (scalingDiagonal a)⁻¹ * u.val = u'.val * (scalingDiagonal a)⁻¹ := by
      change (scalingDiagonal a)⁻¹ * u.val =
        ((scalingDiagonal a)⁻¹ * u.val * scalingDiagonal a) * (scalingDiagonal a)⁻¹
      group
    change ℓ (π (scalingDiagonal a)⁻¹ (π u.val v)) =
      (character (ψ.mulShift (a : F)) u : ℂ) * ℓ (π (scalingDiagonal a)⁻¹ v)
    rw [← Module.End.mul_apply, ← map_mul, he, map_mul, Module.End.mul_apply]
    have hℓ := Representation.IntertwiningMap.isIntertwining
      (π.comp (upperUnipotent n).subtype) (characterRepresentation (character ψ))
      ℓ u' (π (scalingDiagonal a)⁻¹ v)
    change ℓ (π u'.val (π (scalingDiagonal a)⁻¹ v)) =
      (character ψ u' : ℂ) * ℓ (π (scalingDiagonal a)⁻¹ v) at hℓ
    rw [hℓ]
    have hc : character ψ u' = character (ψ.mulShift (a : F)) u :=
      congrArg (fun χ : Character ℂ (upperUnipotent n) => χ u) (character_scale ψ a)
    change (character ψ u' : ℂ) * _ = _
    rw [hc]

/-- Changing the additive character by a nonzero scalar preserves nonvanishing of a Whittaker
functional. -/
theorem scaleFunctional_ne_zero (π : Representation ℂ (GeneralLinear n F) V)
    (ψ : AddChar F ℂ) (a : Fˣ) (ℓ : functionals π ψ) (hℓ : ℓ ≠ 0) :
    scaleFunctional π ψ a ℓ ≠ 0 := by
  intro he
  apply hℓ
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  have hz := congrArg (fun L : functionals π (ψ.mulShift (a : F)) =>
    L (π (scalingDiagonal a) v)) he
  change ℓ v = 0
  change ℓ (π (scalingDiagonal a)⁻¹ (π (scalingDiagonal a) v)) = 0 at hz
  simpa only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
    Module.End.one_apply] using hz

/-- The model map is exactly `W(g) ↦ W(dₐ⁻¹ g)`, as in the change-of-character exercise. -/
theorem modelMap_scaleFunctional (π : Representation ℂ (GeneralLinear n F) V)
    (ψ : AddChar F ℂ) (a : Fˣ) (ℓ : functionals π ψ) (v : V) :
    (modelMap π (ψ.mulShift (a : F)) (scaleFunctional π ψ a ℓ) v).val =
      fun g => (modelMap π ψ ℓ v).val ((scalingDiagonal a)⁻¹ * g) := by
  funext g
  change ℓ (π (scalingDiagonal a)⁻¹ (π g v)) = ℓ (π ((scalingDiagonal a)⁻¹ * g) v)
  rw [map_mul, Module.End.mul_apply]

end FiniteGeneralLinear.Whittaker
