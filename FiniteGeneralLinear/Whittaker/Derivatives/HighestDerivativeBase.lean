module

public import FiniteGeneralLinear.Whittaker.Derivatives.DerivativeWhittaker
public import FiniteGeneralLinear.FiniteGroup.Constituents.SplittingInvariants

/-! # The final step of a highest-derivative tower

When the next character derivative vanishes, the last-column radical
acts trivially on the whole space. Thus the remaining derivative is a
nonzero general-linear representation. This is the step in Carmon's
Definition 6.11 and Lemma 6.12 that ends a highest-derivative tower.

## References

- Carmon2023, §6.1.2; Math738Lectures, Theorem 6.8 and its proof.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F V : Type*} [Field F] [Finite F] {n : ℕ}
  [AddCommGroup V] [Module ℂ V]

theorem psiMinus_eq_top_of_phiMinus_eq_bot (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (π : Representation ℂ (mirabolic (F := F) (n + 1)) V)
    (hφ : PhiMinusSpace ψ π = ⊥) : PsiMinusSpace π = ⊤ := by
  let : Subsingleton (PhiMinusSpace ψ π) :=
    Submodule.subsingleton_iff_eq_bot.mpr hφ
  apply eq_top_iff.mpr
  intro v _ u
  change π u.val v = v
  apply fixed_of_equiv_prod π (phiPlus ψ (phiMinus ψ π)) (psiPlus (psiMinus π))
    (bernsteinZelevinskySplitting ψ hψ π) u.val ?_ ?_ v
  · intro w
    apply Subtype.ext
    funext x
    exact Subsingleton.elim _ _
  · intro w
    change psiMinus π (mirabolicQuotient u.val) w = w
    rw [u.property, map_one]
    rfl

theorem psiMinus_ne_bot_of_phiMinus_eq_bot [Nontrivial V]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (π : Representation ℂ (mirabolic (F := F) (n + 1)) V)
    (hφ : PhiMinusSpace ψ π = ⊥) : PsiMinusSpace π ≠ ⊥ := by
  rw [psiMinus_eq_top_of_phiMinus_eq_bot ψ hψ π hφ]
  exact top_ne_bot

end FiniteGeneralLinear.Whittaker
