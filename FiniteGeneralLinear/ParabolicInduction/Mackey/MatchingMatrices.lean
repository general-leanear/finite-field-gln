module

public import FiniteGeneralLinear.ParabolicInduction.Bruhat.ParameterMatrices

/-!
# Matching parameter matrices

A parameter matrix with exactly one positive entry in each row and column is
exactly a degree-preserving bijection between its row and column labels. These
are the double cosets that survive cuspidal Jacquet vanishing in Theorem 3.18.

## References

- Carmon2023, Theorems 3.15 and 3.18 (tabular multiplicity and
cuspidal intertwiners);
  Math738Lectures, Chapter 4, sections on parabolic induction and cuspidal representations.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.ParameterMatrix

variable {n : ℕ} {μ ν : Composition n}

/-- Exactly one positive cell occurs in every row and every column. -/
structure IsMatching (A : ParameterMatrix μ ν) : Prop where
  row : ∀ i, ∃! j, 0 < A i j
  column : ∀ j, ∃! i, 0 < A i j

instance : Fintype {A : ParameterMatrix μ ν // A.IsMatching} := Fintype.ofFinite _

namespace IsMatching

variable {A : ParameterMatrix μ ν} (hA : A.IsMatching)

/-- The matching column of a row. -/
def columnOf (i : Fin μ.length) : Fin ν.length := (hA.row i).choose

/-- The matching row of a column. -/
def rowOf (j : Fin ν.length) : Fin μ.length := (hA.column j).choose

theorem columnOf_pos (i) : 0 < A i (hA.columnOf i) := (hA.row i).choose_spec.1

theorem rowOf_pos (j) : 0 < A (hA.rowOf j) j := (hA.column j).choose_spec.1

theorem columnOf_eq (i j) (h : 0 < A i j) : hA.columnOf i = j :=
  ((hA.row i).choose_spec.2 j h).symm

theorem rowOf_eq (i j) (h : 0 < A i j) : hA.rowOf j = i :=
  ((hA.column j).choose_spec.2 i h).symm

/-- The unique positive cells define a bijection of labels. -/
def equiv : Fin μ.length ≃ Fin ν.length where
  toFun := hA.columnOf
  invFun := hA.rowOf
  left_inv i := hA.rowOf_eq i _ (hA.columnOf_pos i)
  right_inv j := hA.columnOf_eq _ j (hA.rowOf_pos j)

@[simp]
theorem equiv_pos (i) : 0 < A i (hA.equiv i) := hA.columnOf_pos i

/-- All remaining entries are zero. -/
theorem entry_eq_zero (i j) (h : hA.equiv i ≠ j) : A i j = 0 := by
  by_contra he
  exact h (hA.columnOf_eq i j (Nat.pos_of_ne_zero he))

/-- The unique positive cell is the whole row margin. -/
theorem entry_eq_row (i) : A i (hA.equiv i) = μ.blocksFun i := by
  rw [← A.row_sum i]
  symm
  apply Finset.sum_eq_single (hA.equiv i)
  · intro j _ hj
    exact hA.entry_eq_zero i j (Ne.symm hj)
  · simp

/-- The matching respects the block degrees. -/
theorem degree_eq (i) : μ.blocksFun i = ν.blocksFun (hA.equiv i) := by
  rw [← hA.entry_eq_row, ← A.col_sum]
  symm
  apply Finset.sum_eq_single i
  · intro j _ hji
    exact hA.entry_eq_zero j (hA.equiv i) (fun h => hji (hA.equiv.injective h))
  · simp

/-- Matching matrices only occur between compositions of the same length. -/
theorem length_eq (hA : A.IsMatching) : μ.length = ν.length := by
  simpa using Fintype.card_congr hA.equiv

end IsMatching

/-- The bijections that match the block degrees. -/
abbrev DegreeMatching (μ ν : Composition n) :=
  {e : Fin μ.length ≃ Fin ν.length // ∀ i, μ.blocksFun i = ν.blocksFun (e i)}

/-- The parameter matrix of a degree-preserving matching. -/
def ofMatching (e : DegreeMatching μ ν) : ParameterMatrix μ ν where
  entries i j := if e.val i = j then μ.blocksFun i else 0
  row_sum i := by simp
  col_sum j := by
    classical
    rw [Finset.sum_eq_single (e.val.symm j)]
    · simp [e.property]
    · intro i _ hi
      simp only [ite_eq_right_iff]
      intro hij
      exact (hi (e.val.eq_symm_apply.mpr hij)).elim
    · simp

@[simp]
theorem ofMatching_apply (e : DegreeMatching μ ν) (i j) :
    ofMatching e i j = if e.val i = j then μ.blocksFun i else 0 := rfl

theorem ofMatching_isMatching (e : DegreeMatching μ ν) : (ofMatching e).IsMatching := by
  classical
  constructor
  · intro i
    refine ⟨e.val i, ?_, ?_⟩
    · simp only [ofMatching_apply, ite_true]
      exact μ.one_le_blocksFun i
    · intro j hj
      by_contra he
      simp [ofMatching_apply, Ne.symm he] at hj
  · intro j
    refine ⟨e.val.symm j, ?_, ?_⟩
    · simp only [ofMatching_apply, Equiv.apply_symm_apply, ite_true]
      exact μ.one_le_blocksFun (e.val.symm j)
    · intro i hi
      by_cases he : e.val i = j
      · exact e.val.eq_symm_apply.mpr he
      · simp [ofMatching_apply, he] at hi

/-- The matching-matrix classification used in the cuspidal inner-product formula. -/
def matchingEquiv : {A : ParameterMatrix μ ν // A.IsMatching} ≃ DegreeMatching μ ν where
  toFun A := ⟨A.property.equiv, A.property.degree_eq⟩
  invFun e := ⟨ofMatching e, ofMatching_isMatching e⟩
  left_inv A := by
    apply Subtype.ext
    apply ParameterMatrix.ext
    funext i j
    classical
    change (if A.property.equiv i = j then μ.blocksFun i else 0) = A.val i j
    split_ifs with h
    · subst j
      exact (A.property.entry_eq_row i).symm
    · exact (A.property.entry_eq_zero i j h).symm
  right_inv e := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    apply (ofMatching_isMatching e).columnOf_eq
    simp only [ofMatching_apply, ite_true]
    exact μ.one_le_blocksFun i

end FiniteGeneralLinear.ParameterMatrix
