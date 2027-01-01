module

public import FiniteGeneralLinear.Whittaker.Derivatives.DerivativeEmbedding
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Disjoint cuspidal supports exclude common lower derivatives

## References

- Related support under derivatives: Math738Lectures, Chapter 6, cuspidal-derivative discussion;
  Carmon2023, §6.1.2.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F V W U : Type*} [Field F] [Finite F] {n m : ℕ}
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
  [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]

omit [Module.Finite ℂ W] in
/-- Every positive-degree constituent of an untwisted derivative has support in the original. -/
theorem DerivativeEmbedding.cuspidalSupport_le
    {π : Representation ℂ (GeneralLinear n F) V} [Representation.IsIrreducible π]
    {ρ : Representation ℂ (mirabolic (F := F) m) W} {h : m + 1 ≤ n}
    (E : DerivativeEmbedding π ρ h) (hm : 0 < m)
    (τ : Representation ℂ (GeneralLinear m F) U) [Representation.IsIrreducible τ]
    (A : τ.IntertwiningMap (psiMinus ρ)) (hA : A ≠ 0) :
    cuspidalSupport τ ≤ cuspidalSupport π := by
  apply cuspidalSupport_le_of_twoFirstJacquet _ π τ ((E.psiMinusToJacquet hm).comp A)
  intro hz
  apply hA
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro u
  apply E.psiMinusToJacquet_injective hm
  exact (congrArg (fun B => B u) hz).trans (map_zero (E.psiMinusToJacquet hm)).symm

variable {V' W' : Type*} [AddCommGroup V'] [Module ℂ V'] [Module.Finite ℂ V']
  [AddCommGroup W'] [Module ℂ W'] [Module.Finite ℂ W'] {n' : ℕ}

/-- Two derivative towers from disjoint supports have no common positive-degree derivative. -/
theorem finrank_psiMinus_hom_eq_zero_of_disjoint
    {π : Representation ℂ (GeneralLinear n F) V} [Representation.IsIrreducible π]
    {τ : Representation ℂ (GeneralLinear n' F) V'} [Representation.IsIrreducible τ]
    {ρ : Representation ℂ (mirabolic (F := F) m) W}
    {σ : Representation ℂ (mirabolic (F := F) m) W'}
    {h : m + 1 ≤ n} {h' : m + 1 ≤ n'}
    (E : DerivativeEmbedding π ρ h) (E' : DerivativeEmbedding τ σ h')
    (hm : 0 < m) (hd : Disjoint (cuspidalSupport π) (cuspidalSupport τ)) :
    Module.finrank ℂ (Representation.IntertwiningMap (psiMinus ρ) (psiMinus σ)) = 0 := by
  classical
  rw [finrank_intertwining_eq_zero_iff]
  intro χ
  by_contra hn
  have hρ : multiplicity χ (psiMinus ρ) ≠ 0 := fun hz => hn (Or.inl hz)
  have hσ : multiplicity χ (psiMinus σ) ≠ 0 := fun hz => hn (Or.inr hz)
  obtain ⟨A, hA⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp (Nat.pos_of_ne_zero hρ)
  obtain ⟨B, hB⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp (Nat.pos_of_ne_zero hσ)
  have h₁ := E.cuspidalSupport_le hm χ.representation A hA
  have h₂ := E'.cuspidalSupport_le hm χ.representation B hB
  have hz : cuspidalSupport χ.representation = 0 := disjoint_self.mp (hd.mono h₁ h₂)
  have he := (cuspidalSupport_eq_zero_iff χ.representation).mp hz
  omega

end FiniteGeneralLinear.Whittaker
