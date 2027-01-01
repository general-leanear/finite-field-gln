module

public import FiniteGeneralLinear.ParabolicInduction.Bruhat.MatrixSwitches
public import Mathlib.Data.Fintype.Fin

/-!
# Theorem 3.8 for arbitrary compositions

Permuting rows and columns gives an equivalence of parameter matrices. Sorting
therefore reduces the counting theorem to the partition case.

## References

- Carmon2023, Definitions 3.6–3.7, Theorem 3.8, Lemma 3.11 and
Theorem 3.12 (parameter matrices
  and Bruhat representatives); Math738Lectures, Chapter 4, section on parabolic induction.
-/

@[expose] public section

namespace FiniteGeneralLinear

open scoped BigOperators

variable {n : ℕ}

theorem card_blocksFun_fiber (μ : Composition n) (t : ℕ) :
    Fintype.card {i : Fin μ.length // μ.blocksFun i = t} = μ.blocks.count t := by
  classical
  rw [Fintype.card_subtype]
  convert Fin.card_filter_univ_eq_vector_get_eq_count t
    (⟨μ.blocks, rfl⟩ : List.Vector ℕ μ.length) using 1 <;> rfl

theorem sorted_blocks_perm (μ : Composition n) : (sorted μ).blocks.Perm μ.blocks :=
  List.mergeSort_perm _ _

/-- Reindex the parts without losing the identity of equal-sized blocks. -/
noncomputable def sortedBlocksEquiv (μ : Composition n) : Fin μ.length ≃ Fin (sorted μ).length :=
  Equiv.ofFiberEquiv (f := μ.blocksFun) (g := (sorted μ).blocksFun)
    (fun t => Fintype.equivOfCardEq (by
    rw [card_blocksFun_fiber, card_blocksFun_fiber]
    exact ((sorted_blocks_perm μ).count_eq t).symm))

@[simp]
theorem sortedBlocksEquiv_blocksFun (μ : Composition n) (i : Fin μ.length) :
    (sorted μ).blocksFun (sortedBlocksEquiv μ i) = μ.blocksFun i := by
  unfold sortedBlocksEquiv
  exact Equiv.ofFiberEquiv_map _ _

@[simp]
theorem conjugate_sorted (μ : Composition n) : conjugate (sorted μ) = conjugate μ := by
  simp [conjugate, sorted]

namespace ParameterMatrix

variable {μ ν μ' ν' : Composition n}

/-- Transport parameter matrices along margin-preserving row and column bijections. -/
def reindexEquiv (er : Fin μ.length ≃ Fin μ'.length) (ec : Fin ν.length ≃ Fin ν'.length)
    (hr : ∀ i, μ'.blocksFun (er i) = μ.blocksFun i)
    (hc : ∀ j, ν'.blocksFun (ec j) = ν.blocksFun j) :
    ParameterMatrix μ ν ≃ ParameterMatrix μ' ν' where
  toFun A :=
    { entries i j := A (er.symm i) (ec.symm j)
      row_sum i := by
        rw [Equiv.sum_comp ec.symm, A.row_sum]
        simpa using (hr (er.symm i)).symm
      col_sum j := by
        rw [Equiv.sum_comp er.symm (fun i => A i (ec.symm j)), A.col_sum]
        simpa using (hc (ec.symm j)).symm }
  invFun A :=
    { entries i j := A (er i) (ec j)
      row_sum i := by rw [Equiv.sum_comp ec, A.row_sum, hr]
      col_sum j := by rw [Equiv.sum_comp er (fun i => A i (ec j)), A.col_sum, hc] }
  left_inv A := by ext i j; simp
  right_inv A := by ext i j; simp

/-- Sorting does not change the set of zero-one matrices up to equivalence. -/
noncomputable def zeroOneSortedEquiv (μ ν : Composition n) :
    {A : ParameterMatrix μ ν // A.IsZeroOne} ≃
      {A : ParameterMatrix (sorted μ) (sorted ν) // A.IsZeroOne} :=
  (reindexEquiv (sortedBlocksEquiv μ) (sortedBlocksEquiv ν)
    (sortedBlocksEquiv_blocksFun μ) (sortedBlocksEquiv_blocksFun ν)).subtypeEquiv (by
      intro A
      constructor
      · intro h i j
        exact h _ _
      · intro h i j
        simpa [reindexEquiv] using h (sortedBlocksEquiv μ i) (sortedBlocksEquiv ν j))

theorem card_zeroOne_eq_card_sorted (μ ν : Composition n) :
    Fintype.card {A : ParameterMatrix μ ν // A.IsZeroOne} =
      Fintype.card {A : ParameterMatrix (sorted μ) (sorted ν) // A.IsZeroOne} :=
  Fintype.card_congr (zeroOneSortedEquiv μ ν)

/-- Theorem 3.8: precisely one zero-one matrix for conjugate margins. -/
theorem card_zeroOne_eq_one_iff_sorted (μ ν : Composition n) :
    Fintype.card {A : ParameterMatrix μ ν // A.IsZeroOne} = 1 ↔
      sorted μ = conjugate ν := by
  rw [card_zeroOne_eq_card_sorted]
  simpa only [conjugate_sorted] using
    card_zeroOne_eq_one_iff (μ := sorted μ) (ν := sorted ν)
      (ordered_isPartition _) (ordered_isPartition _)

/-- Theorem 3.8: no zero-one matrices when conjugate dominance fails. -/
theorem card_zeroOne_eq_zero_iff_sorted (μ ν : Composition n) :
    Fintype.card {A : ParameterMatrix μ ν // A.IsZeroOne} = 0 ↔
      ¬ Dominates (conjugate ν) μ := by
  rw [card_zeroOne_eq_card_sorted]
  simpa only [conjugate_sorted, Dominates, sorted_sorted] using
    card_zeroOne_eq_zero_iff (μ := sorted μ) (ν := sorted ν)
      (ordered_isPartition _) (ordered_isPartition _)

/-- Theorem 3.8: more than one zero-one matrix in the strict-dominance case. -/
theorem one_lt_card_zeroOne_iff_sorted (μ ν : Composition n) :
    1 < Fintype.card {A : ParameterMatrix μ ν // A.IsZeroOne} ↔
      Dominates (conjugate ν) μ ∧ sorted μ ≠ conjugate ν := by
  rw [card_zeroOne_eq_card_sorted]
  simpa only [conjugate_sorted, Dominates, sorted_sorted] using
    one_lt_card_zeroOne_iff (μ := sorted μ) (ν := sorted ν)
      (ordered_isPartition _) (ordered_isPartition _)

/-- Existence criterion without an ordering assumption on the margins. -/
theorem exists_zeroOne_iff_sorted (μ ν : Composition n) :
    (∃ A : ParameterMatrix μ ν, A.IsZeroOne) ↔ Dominates (conjugate ν) μ := by
  have h := card_zeroOne_eq_zero_iff_sorted μ ν
  rw [Fintype.card_eq_zero_iff] at h
  simpa only [isEmpty_subtype, not_forall, not_not] using not_congr h

end ParameterMatrix

end FiniteGeneralLinear
