module

public import FiniteGeneralLinear.Whittaker.Derivatives.DerivativeSign
public import FiniteGeneralLinear.FiniteGroup.Duality.DualFunctors

/-! # Bernstein--Zelevinsky functors and
contragredience

Duality naturally inverts the character in the two `Φ` functors. Conjugation
by `diag(-I,1)` also gives the fixed-character equivalences in the lectures.

## References

- Carmon2023, §6.1.2
(Bernstein–Zelevinsky derivatives); Math738Lectures,
Chapter 6, derivative
  decomposition theorem and the duality exercise following it.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F V : Type*} [Field F] {n : ℕ} [AddCommGroup V] [Module ℂ V]

/-- The inertia character for the inverse additive character is the inverse inertia character. -/
@[simp] theorem inertiaCharacter_neg (ψ : AddChar F ℂ) :
    inertiaCharacter (n := n) (-ψ) = (inertiaCharacter ψ)⁻¹ := by
  ext g
  simp only [inertiaCharacter_apply, MonoidHom.inv_apply, Units.val_inv_eq_inv_val,
    AddChar.neg_apply']

/-- Inflation commutes with duality even without finiteness. -/
theorem psiPlus_dual (σ : Representation ℂ (GeneralLinear n F) V) :
    Representation.dual (psiPlus σ) = psiPlus σ.dual :=
  representation_dual_comp σ mirabolicQuotient

variable [Finite F] [Module.Finite ℂ V]

/-- `Ψ⁻` commutes with contragredience. -/
def psiMinusDualEquiv (π : Representation ℂ (mirabolic (F := F) n) V) :
    Representation.Equiv (Representation.dual (psiMinus π)) (psiMinus π.dual) :=
  splitJacquetDualEquiv mirabolicQuotient mirabolicSection π

/-- The direct duality formula for the character derivative inverts the character. -/
def phiMinusDualNegEquiv (ψ : AddChar F ℂ)
    (π : Representation ℂ (mirabolic (F := F) (n + 1)) V) :
    Representation.Equiv (Representation.dual (phiMinus ψ π)) (phiMinus (-ψ) π.dual) := by
  unfold phiMinus
  rw [inertiaCharacter_neg, ← representation_dual_comp]
  exact twistedSplitJacquetDualEquiv inertiaQuotient inertiaSection
    (inertiaCharacter ψ) (π.comp (mirabolicInertia n).subtype)

/-- The direct duality formula for character induction inverts the character. -/
def phiPlusDualNegEquiv (ψ : AddChar F ℂ)
    (σ : Representation ℂ (mirabolic (F := F) n) V) :
    Representation.Equiv (Representation.dual (phiPlus ψ σ)) (phiPlus (-ψ) σ.dual) := by
  have e := inducedDualEquiv (mirabolicInertia n)
    (characterTwist (σ.comp inertiaQuotient) (inertiaCharacter ψ))
  have he : (characterTwist (σ.comp inertiaQuotient) (inertiaCharacter ψ)).dual =
      characterTwist (σ.dual.comp inertiaQuotient) (inertiaCharacter (-ψ)) := by
    rw [characterTwist_dual, representation_dual_comp, inertiaCharacter_neg]
  rw [he] at e
  exact e

/-- `Φ⁻` commutes with duality after the explicit identification of opposite characters. -/
def phiMinusDualEquiv (ψ : AddChar F ℂ)
    (π : Representation ℂ (mirabolic (F := F) (n + 1)) V) :
    Representation.Equiv (Representation.dual (phiMinus ψ π)) (phiMinus ψ π.dual) :=
  (phiMinusDualNegEquiv ψ π).trans (phiMinusSignEquiv ψ π.dual).symm

/-- `Φ⁺` commutes with duality after identifying opposite characters. -/
def phiPlusDualEquiv (ψ : AddChar F ℂ)
    (σ : Representation ℂ (mirabolic (F := F) n) V) :
    Representation.Equiv (Representation.dual (phiPlus ψ σ)) (phiPlus ψ σ.dual) :=
  (phiPlusDualNegEquiv ψ σ).trans (phiPlusSignEquiv ψ σ.dual).symm

end FiniteGeneralLinear.Whittaker
