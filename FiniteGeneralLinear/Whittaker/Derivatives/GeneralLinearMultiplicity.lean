module

public import FiniteGeneralLinear.Whittaker.Derivatives.DerivativeRestriction
public import FiniteGeneralLinear.Whittaker.Derivatives.MirabolicMultiplicity

/-! # Multiplicities in the general linear restriction of a derivative stage

## References

- Math738Lectures, Corollary 6.12; Carmon2023, §4.2 (Whittaker
vectors).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F V W U : Type*} [Field F] [Finite F] {n m : ℕ}
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
  [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]

/-- Disjoint cuspidal supports exclude an irreducible from the general linear part of a proper
derivative. -/
theorem finrank_psiMinus_irreducible_hom_eq_zero_of_disjoint
    {π : Representation ℂ (GeneralLinear n F) V} [Representation.IsIrreducible π]
    {ρ : Representation ℂ (mirabolic (F := F) (m + 1)) W} {h : m + 1 + 1 ≤ n}
    (E : DerivativeEmbedding π ρ h)
    (σ : Representation ℂ (GeneralLinear (m + 1) F) U) [Representation.IsIrreducible σ]
    (hd : Disjoint (cuspidalSupport π) (cuspidalSupport σ)) :
    Module.finrank ℂ (σ.IntertwiningMap (psiMinus ρ)) = 0 := by
  by_contra hn
  obtain ⟨A, hA⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp (Nat.pos_of_ne_zero hn)
  have he := E.cuspidalSupport_le (Nat.succ_pos m) σ A hA
  have hz : cuspidalSupport σ = 0 := disjoint_self.mp (hd.mono_left he)
  have hm := (cuspidalSupport_eq_zero_iff σ).mp hz
  omega

-- Restriction of the Bernstein--Zelevinsky splitting
-- introduces induced function spaces.
/-- Disjoint cuspidal supports bound the general linear multiplicity by the Whittaker dimensions. -/
theorem finrank_generalLinear_hom_le_of_disjoint
    {π : Representation ℂ (GeneralLinear n F) V} [Representation.IsIrreducible π]
    {ρ : Representation ℂ (mirabolic (F := F) (m + 1)) W} {h : m + 1 + 1 ≤ n}
    (E : DerivativeEmbedding π ρ h)
    (σ : Representation ℂ (GeneralLinear (m + 1) F) U) [Representation.IsIrreducible σ]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (hd : Disjoint (cuspidalSupport π) (cuspidalSupport σ)) :
    Module.finrank ℂ (σ.IntertwiningMap (ρ.comp mirabolicSection)) ≤
      Module.finrank ℂ (vectors σ ψ) * Module.finrank ℂ (mirabolicVectors ρ ψ) := by
  classical
  let := Fintype.ofFinite (GeneralLinear (m + 1) F)
  let := Fintype.ofFinite (mirabolic (F := F) m)
  rw [(intertwiningCongr (Representation.Equiv.refl σ)
    (representationCompEquiv mirabolicSection (bernsteinZelevinskySplitting ψ hψ ρ))).finrank_eq]
  change Module.finrank ℂ (σ.IntertwiningMap
    (Representation.prod ((phiPlus ψ (phiMinus ψ ρ)).comp mirabolicSection)
      ((psiPlus (psiMinus ρ)).comp mirabolicSection))) ≤ _
  rw [finrank_intertwining_prod_right]
  have he : Representation.Equiv ((psiPlus (psiMinus ρ)).comp mirabolicSection) (psiMinus ρ) :=
    Representation.Equiv.mk (LinearEquiv.refl ℂ _) (by
      intro g
      apply LinearMap.ext
      intro v
      change psiMinus ρ (mirabolicQuotient (mirabolicSection g)) v = psiMinus ρ g v
      rw [mirabolicQuotient_section])
  have hz := ((intertwiningCongr (Representation.Equiv.refl σ) he).finrank_eq).trans
    (finrank_psiMinus_irreducible_hom_eq_zero_of_disjoint E σ hd)
  have hp := ((intertwiningCongr (Representation.Equiv.refl σ)
    (phiPlusRestrictEquiv ψ (phiMinus ψ ρ))).finrank_eq).trans
    (coindHomEquiv (mirabolic m).subtype σ (phiMinus ψ ρ)).finrank_eq
  have hb := finrank_mirabolic_hom_le_of_disjoint ψ hψ hd.symm
    (σ.comp (mirabolic m).subtype) (phiMinus ψ ρ)
    (DerivativeEmbedding.restriction σ) (E.phiMinus ψ)
  rw [(phiMinusWhittakerEquiv ψ ρ).finrank_eq] at hb
  have hv : mirabolicVectors (σ.comp (mirabolic m).subtype) ψ = vectors σ ψ := rfl
  rw [hv] at hb
  calc
    _ = Module.finrank ℂ (Representation.IntertwiningMap
      (σ.comp (mirabolic m).subtype) (phiMinus ψ ρ)) + 0 := congrArg₂ Nat.add hp hz
    _ ≤ _ := by simpa only [add_zero] using hb

end FiniteGeneralLinear.Whittaker
