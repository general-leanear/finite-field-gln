module

public import FiniteGeneralLinear.ParabolicInduction.Mackey.MatchingMatrices

/-!
# The diagonal parameter matrix

## References

- Carmon2023, Definitions 3.6–3.7, Theorem 3.8, Lemma 3.11 and
Theorem 3.12 (parameter matrices
  and Bruhat representatives); Math738Lectures, Chapter 4, section on parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.ParameterMatrix

variable {n : ℕ} {μ ν : Composition n}

/-- The matching recovered from a matching matrix is its original matching. -/
theorem ofMatching_equiv (e : DegreeMatching μ ν) : (ofMatching_isMatching e).equiv = e.val :=
  congrArg Subtype.val (matchingEquiv.apply_symm_apply e)

/-- The identity double coset is the diagonal parameter matrix. -/
def diagonal (μ : Composition n) : ParameterMatrix μ μ :=
  ofMatching ⟨Equiv.refl _, fun _ => rfl⟩

@[simp]
theorem diagonal_apply (μ : Composition n) (i j) :
    diagonal μ i j = if i = j then μ.blocksFun i else 0 := rfl

theorem diagonal_isMatching (μ : Composition n) : (diagonal μ).IsMatching :=
  ofMatching_isMatching _

@[simp]
theorem diagonal_equiv (μ : Composition n) : (diagonal_isMatching μ).equiv = Equiv.refl _ :=
  ofMatching_equiv _

/-- A parameter matrix supported on the diagonal is forced by its margins. -/
theorem eq_diagonal_of_offDiagonal_eq_zero (A : ParameterMatrix μ μ)
    (hA : ∀ i j, i ≠ j → A i j = 0) : A = diagonal μ := by
  classical
  apply ParameterMatrix.ext
  funext i j
  rw [diagonal_apply]
  split_ifs with h
  · subst j
    rw [← A.row_sum i]
    symm
    apply Finset.sum_eq_single i
    · intro j _ hji
      exact hA i j hji.symm
    · simp
  · exact hA i j h

end FiniteGeneralLinear.ParameterMatrix
