module

public import FiniteGeneralLinear.ParabolicInduction.Support.JacquetSupport
public import FiniteGeneralLinear.FiniteGroup.Constituents.MultiplicityEmbedding
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Disjoint cuspidal supports exclude common positive Jacquet factors

This is the support-vanishing argument used in Kaplan's trilinear
uniqueness proof, including the comparison of two proper Jacquet modules.

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F V W U : Type*} [Field F] [Finite F]
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
  [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
  {n m a b d : ℕ}

theorem intertwining_twoFirstJacquet_eq_zero_of_disjoint
    (e : Fin a ⊕ Fin b ≃ Fin n) (ha : 0 < a)
    (π : Representation ℂ (GeneralLinear a F) V) [Representation.IsIrreducible π]
    (σ : Representation ℂ (GeneralLinear n F) W) [Representation.IsIrreducible σ]
    (hd : Disjoint (cuspidalSupport π) (cuspidalSupport σ))
    (A : π.IntertwiningMap (twoFirstJacquet e σ)) : A = 0 := by
  by_contra hA
  have hs := cuspidalSupport_le_of_twoFirstJacquet e σ π A hA
  have hz : cuspidalSupport π = 0 := disjoint_self.mp (hd.mono le_rfl hs)
  have hn := (cuspidalSupport_eq_zero_iff π).mp hz
  omega

theorem intertwining_from_twoFirstJacquet_eq_zero_of_disjoint
    (e : Fin a ⊕ Fin b ≃ Fin n) (ha : 0 < a)
    (π : Representation ℂ (GeneralLinear a F) V) [Representation.IsIrreducible π]
    (σ : Representation ℂ (GeneralLinear n F) W) [Representation.IsIrreducible σ]
    (hd : Disjoint (cuspidalSupport π) (cuspidalSupport σ))
    (A : Representation.IntertwiningMap (twoFirstJacquet e σ) π) : A = 0 := by
  by_contra hA
  have hp := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mpr ⟨A, hA⟩
  rw [finrank_intertwining_comm] at hp
  obtain ⟨B, hB⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp hp
  exact hB (intertwining_twoFirstJacquet_eq_zero_of_disjoint e ha π σ hd B)

theorem finrank_twoFirstJacquet_hom_eq_zero_of_disjoint
    (e : Fin a ⊕ Fin b ≃ Fin n) (f : Fin a ⊕ Fin d ≃ Fin m) (ha : 0 < a)
    (π : Representation ℂ (GeneralLinear n F) V) [Representation.IsIrreducible π]
    (σ : Representation ℂ (GeneralLinear m F) W) [Representation.IsIrreducible σ]
    (hd : Disjoint (cuspidalSupport π) (cuspidalSupport σ)) :
    Module.finrank ℂ
      (Representation.IntertwiningMap (twoFirstJacquet e π) (twoFirstJacquet f σ)) = 0 := by
  classical
  rw [finrank_intertwining_eq_zero_iff]
  intro χ
  by_contra hn
  have hπ : multiplicity χ (twoFirstJacquet e π) ≠ 0 := fun hz => hn (Or.inl hz)
  have hσ : multiplicity χ (twoFirstJacquet f σ) ≠ 0 := fun hz => hn (Or.inr hz)
  obtain ⟨A, hA⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp
    (Nat.pos_of_ne_zero hπ)
  obtain ⟨B, hB⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp
    (Nat.pos_of_ne_zero hσ)
  have h₁ := cuspidalSupport_le_of_twoFirstJacquet e π χ.representation A hA
  have h₂ := cuspidalSupport_le_of_twoFirstJacquet f σ χ.representation B hB
  have hz : cuspidalSupport χ.representation = 0 := disjoint_self.mp (hd.mono h₁ h₂)
  have he := (cuspidalSupport_eq_zero_iff χ.representation).mp hz
  omega

theorem intertwining_subrepresentation_twoFirstJacquet_eq_zero_of_disjoint
    (e : Fin a ⊕ Fin b ≃ Fin n) (ha : 0 < a)
    (π : Representation ℂ (GeneralLinear a F) V) [Representation.IsIrreducible π]
    (σ : Representation ℂ (GeneralLinear n F) W) [Representation.IsIrreducible σ]
    (hd : Disjoint (cuspidalSupport π) (cuspidalSupport σ))
    (ρ : Representation ℂ (GeneralLinear a F) U)
    (hρ : IsSubrepresentation ρ (twoFirstJacquet e σ))
    (A : ρ.IntertwiningMap π) : A = 0 := by
  have hle := hρ.finrank_intertwining_le π
  have hzero :
      Module.finrank ℂ (π.IntertwiningMap (twoFirstJacquet e σ)) = 0 := by
    have : Subsingleton (π.IntertwiningMap (twoFirstJacquet e σ)) :=
      ⟨fun B C => (intertwining_twoFirstJacquet_eq_zero_of_disjoint e ha π σ hd B).trans
        (intertwining_twoFirstJacquet_eq_zero_of_disjoint e ha π σ hd C).symm⟩
    exact Module.finrank_zero_of_subsingleton
  rw [hzero, ← finrank_intertwining_comm] at hle
  have : Subsingleton (ρ.IntertwiningMap π) :=
    (Module.finrank_zero_iff (R := ℂ)).mp (Nat.eq_zero_of_le_zero hle)
  exact Subsingleton.elim _ _

/-- The same vanishing when the target is also a proper Jacquet module. -/
theorem intertwining_subrepresentation_jacquets_eq_zero_of_disjoint
    (e : Fin a ⊕ Fin b ≃ Fin n) (f : Fin a ⊕ Fin d ≃ Fin m) (ha : 0 < a)
    (π : Representation ℂ (GeneralLinear n F) V) [Representation.IsIrreducible π]
    (σ : Representation ℂ (GeneralLinear m F) W) [Representation.IsIrreducible σ]
    (hd : Disjoint (cuspidalSupport π) (cuspidalSupport σ))
    (ρ : Representation ℂ (GeneralLinear a F) U)
    (hρ : IsSubrepresentation ρ (twoFirstJacquet f σ))
    (A : ρ.IntertwiningMap (twoFirstJacquet e π)) : A = 0 := by
  have hle := hρ.finrank_intertwining_le (twoFirstJacquet e π)
  rw [finrank_twoFirstJacquet_hom_eq_zero_of_disjoint e f ha π σ hd,
    ← finrank_intertwining_comm] at hle
  have : Subsingleton (ρ.IntertwiningMap (twoFirstJacquet e π)) :=
    (Module.finrank_zero_iff (R := ℂ)).mp (Nat.eq_zero_of_le_zero hle)
  exact Subsingleton.elim _ _

end FiniteGeneralLinear
