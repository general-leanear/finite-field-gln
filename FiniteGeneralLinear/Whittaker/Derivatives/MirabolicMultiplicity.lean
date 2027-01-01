module

public import FiniteGeneralLinear.Whittaker.Derivatives.DerivativeSupport
public import FiniteGeneralLinear.FiniteGroup.Representations.IntertwiningProducts

/-! # Mirabolic multiplicities for disjoint cuspidal supports

## References

- Math738Lectures, Chapter 6, §“Bernstein–Zelevinsky
derivatives”; Carmon2023, §4.2.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F W W' : Type*} [Field F] [Finite F] {m : ℕ}
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
  [AddCommGroup W'] [Module ℂ W'] [Module.Finite ℂ W']

-- The adjunctions compare nested induced and twisted invariant spaces.
/-- One Bernstein--Zelevinsky step splits the
intertwining multiplicity into two derivatives. -/
theorem finrank_mirabolic_hom_step (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (ρ : Representation ℂ (mirabolic (F := F) (m + 1)) W)
    (σ : Representation ℂ (mirabolic (F := F) (m + 1)) W') :
    Module.finrank ℂ (ρ.IntertwiningMap σ) =
      Module.finrank ℂ (Representation.IntertwiningMap (phiMinus ψ ρ) (phiMinus ψ σ)) +
        Module.finrank ℂ (Representation.IntertwiningMap (psiMinus ρ) (psiMinus σ)) := by
  rw [(intertwiningCongr (Representation.Equiv.refl ρ)
    (bernsteinZelevinskySplitting ψ hψ σ)).finrank_eq,
    finrank_intertwining_prod_right,
    (phiMinusPlusAdjunction ψ ρ (phiMinus ψ σ)).finrank_eq,
    (psiMinusPlusAdjunction ρ (psiMinus σ)).finrank_eq]

variable {V V' : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup V'] [Module ℂ V'] [Module.Finite ℂ V'] {n n' : ℕ}

-- Each induction step transports finite-dimensional instances through two derivatives.
/-- Only the terminal Whittaker contribution can remain for disjoint original supports. -/
theorem finrank_mirabolic_hom_le_of_disjoint
    {π : Representation ℂ (GeneralLinear n F) V} [Representation.IsIrreducible π]
    {τ : Representation ℂ (GeneralLinear n' F) V'} [Representation.IsIrreducible τ]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (hd : Disjoint (cuspidalSupport π) (cuspidalSupport τ))
    (ρ : Representation ℂ (mirabolic (F := F) m) W)
    (σ : Representation ℂ (mirabolic (F := F) m) W')
    {h : m + 1 ≤ n} {h' : m + 1 ≤ n'}
    (E : DerivativeEmbedding π ρ h) (E' : DerivativeEmbedding τ σ h') :
    Module.finrank ℂ (ρ.IntertwiningMap σ) ≤
      Module.finrank ℂ (mirabolicVectors ρ ψ) * Module.finrank ℂ (mirabolicVectors σ ψ) := by
  induction m generalizing W W' with
  | zero =>
    have he := LinearMap.finrank_le_finrank_of_injective
      (f := Representation.IntertwiningMap.toLinearMapl (ρ := ρ) (σ := σ))
      (Representation.IntertwiningMap.toLinearMap_injective ρ σ)
    rw [mirabolicVectors_zero ρ ψ, mirabolicVectors_zero σ ψ, finrank_top, finrank_top]
    simpa only [Module.finrank_linearMap] using he
  | succ m ih =>
    rw [finrank_mirabolic_hom_step ψ hψ,
      finrank_psiMinus_hom_eq_zero_of_disjoint E E' (Nat.succ_pos m) hd, add_zero]
    have he := ih (phiMinus ψ ρ) (phiMinus ψ σ) (E.phiMinus ψ) (E'.phiMinus ψ)
    rwa [(phiMinusWhittakerEquiv ψ ρ).finrank_eq,
      (phiMinusWhittakerEquiv ψ σ).finrank_eq] at he

end FiniteGeneralLinear.Whittaker
