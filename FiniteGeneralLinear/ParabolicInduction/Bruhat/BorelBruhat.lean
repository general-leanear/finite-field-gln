module

public import FiniteGeneralLinear.ParabolicInduction.Bruhat.BruhatUniqueness
public import Mathlib.Data.Fintype.Perm

/-!
# The Borel case of Bruhat decomposition

For the all-ones composition, block-preserving permutations are trivial and
parameter matrices are permutation matrices. This gives Corollary 3.13.

## References

- Carmon2023, Lemma 3.11 and Theorems 3.12 and 3.15 (Bruhat
decomposition and parabolic double
  cosets); Math738Lectures, Chapter 4, section on parabolic induction.
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {n : ℕ}

theorem ones_index_val (i : Fin n) : ((Composition.ones n).index i).val = i.val := by
  have h₀ := (Composition.ones n).sizeUpTo_index_le i
  have h₁ := (Composition.ones n).lt_sizeUpTo_index_succ i
  have hi : ((Composition.ones n).index i).val < n := by
    simpa only [Composition.ones_length] using ((Composition.ones n).index i).isLt
  simp only [Composition.ones_sizeUpTo, Fin.val_succ] at h₀ h₁
  omega

theorem ones_index_injective : Function.Injective (Composition.ones n).index := by
  intro i j hij
  apply Fin.ext
  have h := congrArg Fin.val hij
  simpa only [ones_index_val] using h

theorem blockPermutations_ones (n : ℕ) : blockPermutations (Composition.ones n) = ⊥ := by
  apply le_antisymm
  · intro w hw
    change w = 1
    exact Equiv.ext (fun x => ones_index_injective (hw x))
  · exact bot_le

/-- Parameter matrices for the all-ones composition are precisely permutations. -/
noncomputable def onesParameterEquiv (n : ℕ) :
    Equiv.Perm (Fin n) ≃ ParameterMatrix (Composition.ones n) (Composition.ones n) :=
  Equiv.ofBijective (parameterOfPermutation (Composition.ones n) (Composition.ones n)) (by
    constructor
    · intro w w' h
      have hd := (permutation_doubleCoset_iff (Composition.ones n) (Composition.ones n) w w').mpr h
      obtain ⟨u, hu, v, hv, he⟩ := DoubleCoset.eq.mp hd
      rw [blockPermutations_ones, Subgroup.mem_bot] at hu hv
      simpa [hu, hv] using he.symm
    · intro A
      exact ⟨A.permutation, A.parameterOfPermutation_permutation⟩)

@[simp]
theorem onesParameterEquiv_symm_apply
    (A : ParameterMatrix (Composition.ones n) (Composition.ones n)) :
    (onesParameterEquiv n).symm A = A.permutation := by
  apply (onesParameterEquiv n).injective
  simp only [Equiv.apply_symm_apply]
  exact A.parameterOfPermutation_permutation.symm

/-- Corollary 3.13: the symmetric group parametrizes `B\GL_n/B`. -/
noncomputable def borelBruhatEquiv (F : Type*) [Field F] (n : ℕ) :
    Equiv.Perm (Fin n) ≃ DoubleCoset.Quotient
      (↑(borel (F := F) n) : Set (GeneralLinear n F))
      (↑(borel (F := F) n) : Set (GeneralLinear n F)) :=
  (onesParameterEquiv n).trans (bruhatEquiv (Composition.ones n) (Composition.ones n))

@[simp]
theorem borelBruhatEquiv_apply (F : Type*) [Field F] (w : Equiv.Perm (Fin n)) :
    borelBruhatEquiv F n w = DoubleCoset.mk (borel n) (borel n)
      (permutationMatrix (F := F) w) := by
  have he : (parameterOfPermutation (Composition.ones n) (Composition.ones n) w).permutation =
      w := by
    exact (onesParameterEquiv_symm_apply (onesParameterEquiv n w)).symm.trans
      ((onesParameterEquiv n).symm_apply_apply w)
  change DoubleCoset.mk (borel n) (borel n)
    (parameterOfPermutation (Composition.ones n) (Composition.ones n) w).representative = _
  rw [ParameterMatrix.representative, he]

/-- There are `n!` Borel double cosets, independently of the coefficient field. -/
theorem card_borel_doubleCosets (F : Type*) [Field F] (n : ℕ) :
    Nat.card (DoubleCoset.Quotient
      (↑(borel (F := F) n) : Set (GeneralLinear n F))
      (↑(borel (F := F) n) : Set (GeneralLinear n F))) = n.factorial := by
  rw [← Nat.card_congr (borelBruhatEquiv F n), Nat.card_eq_fintype_card]
  simp [Fintype.card_perm]

end FiniteGeneralLinear
