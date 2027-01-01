module

public import FiniteGeneralLinear.ParabolicInduction.Bruhat.ParameterMatrices

/-! # Constant-row parameter matrices and entrywise rigidity

## References

- Carmon2023, Definitions 3.6–3.7, Theorem 3.8, Lemma 3.11 and
Theorem 3.12 (parameter matrices
  and Bruhat representatives); Math738Lectures, Chapter 4, section on parabolic induction.
-/

@[expose] public section

namespace FiniteGeneralLinear.ParameterMatrix

variable {n : ℕ} {μ ν : Composition n}

/-- The parameter matrix whose entries in row `i` all equal `a i`, under the required margin
identities. -/
def constantRows (a : Fin μ.length → ℕ)
    (hr : ∀ i, μ.blocksFun i = ν.length * a i)
    (hc : ∀ j, ν.blocksFun j = ∑ i, a i) : ParameterMatrix μ ν where
  entries i _ := a i
  row_sum i := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]; exact (hr i).symm
  col_sum j := (hc j).symm

/-- The constant-row parameter matrix has the prescribed value at every entry in a row. -/
@[simp] theorem constantRows_apply (a : Fin μ.length → ℕ)
    (hr : ∀ i, μ.blocksFun i = ν.length * a i)
    (hc : ∀ j, ν.blocksFun j = ∑ i, a i) (i j) : constantRows a hr hc i j = a i := rfl

/-- Matrices with fixed margins cannot be strictly ordered entrywise. -/
theorem eq_of_le {A B : ParameterMatrix μ ν} (hle : ∀ i j, A i j ≤ B i j) : A = B := by
  apply ParameterMatrix.ext
  funext i j
  by_contra hne
  have hh : ∑ t, A t j < ∑ t, B t j :=
    Finset.sum_lt_sum (fun t _ => hle t j)
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i j) hne⟩
  rw [A.col_sum, B.col_sum] at hh
  exact lt_irrefl _ hh

end FiniteGeneralLinear.ParameterMatrix
