module

public import FiniteGeneralLinear.Whittaker.Derivatives.BernsteinZelevinsky
public import FiniteGeneralLinear.FiniteGroup.Induction.InductionSection

/-! # Restricting a character derivative's induction to the smaller general linear group -/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F V : Type*} [Field F] {n : ℕ} [AddCommGroup V] [Module ℂ V]

/-- The restriction of `Φ⁺σ` to `GL_(n+1)` is ordinary induction from `M_(n+1)`. -/
def phiPlusRestrictEquiv (ψ : AddChar F ℂ)
    (σ : Representation ℂ (mirabolic (F := F) n) V) :
    Representation.Equiv ((phiPlus ψ σ).comp mirabolicSection)
      (induced (mirabolic n) σ) := by
  let e := inductionRestrictSection mirabolicQuotient mirabolicSection
    mirabolicQuotient_section (mirabolic n)
    (characterTwist (σ.comp inertiaQuotient) (inertiaCharacter ψ))
  apply e.trans
  apply coindEquiv
  refine Representation.Equiv.mk (LinearEquiv.refl ℂ V) ?_
  intro g
  apply LinearMap.ext
  intro v
  change (inertiaCharacter ψ (inertiaSection g) : ℂ) •
    σ (inertiaQuotient (inertiaSection g)) v = σ g v
  rw [inertiaCharacter_section, inertiaQuotient_section, Units.val_one, one_smul]

end FiniteGeneralLinear.Whittaker
