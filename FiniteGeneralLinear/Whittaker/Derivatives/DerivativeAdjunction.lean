module

public import FiniteGeneralLinear.Whittaker.Derivatives.BernsteinZelevinsky
public import FiniteGeneralLinear.FiniteGroup.Induction.InductionAdjunction
public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterTwistAdjunction

/-! # The other adjunction for character derivatives -/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F V W : Type*} [Field F] [Finite F] {n : ℕ}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- `Φ⁺` is left adjoint to `Φ⁻` as well as right adjoint. -/
def phiPlusMinusAdjunction (ψ : AddChar F ℂ)
    (σ : Representation ℂ (mirabolic (F := F) n) V)
    (π : Representation ℂ (mirabolic (F := F) (n + 1)) W) :
    Representation.IntertwiningMap (phiPlus ψ σ) π ≃ₗ[ℂ]
      Representation.IntertwiningMap σ (phiMinus ψ π) := by
  let := Fintype.ofFinite (mirabolic (F := F) (n + 1))
  let := Fintype.ofFinite (mirabolicInertia (F := F) n)
  exact (inductionLeftAdjunction (mirabolicInertia n)
      (characterTwist (σ.comp inertiaQuotient) (inertiaCharacter ψ)) π).trans
    ((characterTwistLeftHomEquiv (σ.comp inertiaQuotient) (π.comp (mirabolicInertia n).subtype)
        (inertiaCharacter ψ)).trans
      (inflationJacquetAdjunction inertiaQuotient inertiaSection inertiaQuotient_section
        (characterTwist (π.comp (mirabolicInertia n).subtype) (inertiaCharacter ψ)⁻¹) σ))

end FiniteGeneralLinear.Whittaker
