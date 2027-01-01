module

public import FiniteGeneralLinear.Core.Compositions

/-!
# Parameter matrices (§3.1)

Natural-number matrices with prescribed row and column sums. Zero-sized cells
remain in the indexing, as required by Remark 3.10.

## References

- Carmon2023, Definitions 3.6–3.7, Theorem 3.8, Lemma 3.11 and
Theorem 3.12 (parameter matrices
  and Bruhat representatives); Math738Lectures, Chapter 4, section on parabolic induction.
-/

@[expose] public section

namespace FiniteGeneralLinear

open scoped BigOperators

variable {n : ℕ}

/-- Definition 3.6. -/
@[ext]
structure ParameterMatrix (μ ν : Composition n) where
  /-- The nonnegative cell dimensions, with row and column sums fixed by the two compositions. -/
  entries : Fin μ.length → Fin ν.length → ℕ
  row_sum (i) : ∑ j, entries i j = μ.blocksFun i
  col_sum (j) : ∑ i, entries i j = ν.blocksFun j

namespace ParameterMatrix

variable {μ ν : Composition n}

instance : CoeFun (ParameterMatrix μ ν) (fun _ => Fin μ.length → Fin ν.length → ℕ) :=
  ⟨entries⟩

/-- Definition 3.7. -/
def IsZeroOne (A : ParameterMatrix μ ν) : Prop := ∀ i j, A i j ≤ 1

instance (A : ParameterMatrix μ ν) : Decidable A.IsZeroOne := inferInstanceAs
  (Decidable (∀ i j, A i j ≤ 1))

theorem isZeroOne_iff (A : ParameterMatrix μ ν) :
    A.IsZeroOne ↔ ∀ i j, A i j = 0 ∨ A i j = 1 := by
  simp only [IsZeroOne, Nat.le_one_iff_eq_zero_or_eq_one]

/-- Exchange the row and column compositions of a parameter matrix. -/
def transpose (A : ParameterMatrix μ ν) : ParameterMatrix ν μ where
  entries i j := A j i
  row_sum := A.col_sum
  col_sum := A.row_sum

@[simp] theorem transpose_apply (A : ParameterMatrix μ ν) (i j) : A.transpose i j = A j i := rfl

@[simp] theorem transpose_transpose (A : ParameterMatrix μ ν) : A.transpose.transpose = A := rfl

/-- Transposition as an equivalence between parameter matrices with the two margins exchanged. -/
def transposeEquiv : ParameterMatrix μ ν ≃ ParameterMatrix ν μ where
  toFun := transpose
  invFun := transpose
  left_inv := transpose_transpose
  right_inv := transpose_transpose

theorem IsZeroOne.transpose {A : ParameterMatrix μ ν} (h : A.IsZeroOne) :
    A.transpose.IsZeroOne := fun i j => h j i

theorem entry_le_row (A : ParameterMatrix μ ν) (i j) : A i j ≤ μ.blocksFun i := by
  rw [← A.row_sum i]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

theorem entry_le_col (A : ParameterMatrix μ ν) (i j) : A i j ≤ ν.blocksFun j :=
  A.transpose.entry_le_row j i

theorem entry_le_total (A : ParameterMatrix μ ν) (i j) : A i j ≤ n :=
  (A.entry_le_row i j).trans (μ.blocks_le (μ.blocksFun_mem_blocks i))

/-- Parameter matrices with fixed margins form a finite type. -/
instance : Finite (ParameterMatrix μ ν) := by
  apply Finite.of_injective
    (fun A : ParameterMatrix μ ν => fun i j => (⟨A i j, Nat.lt_succ_of_le
      (A.entry_le_total i j)⟩ : Fin (n + 1)))
  intro A B h
  apply ParameterMatrix.ext
  funext i j
  exact congrArg Fin.val (congrFun (congrFun h i) j)

noncomputable instance : Fintype (ParameterMatrix μ ν) := Fintype.ofFinite _

theorem total_sum (A : ParameterMatrix μ ν) : ∑ i, ∑ j, A i j = n := by
  simp_rw [A.row_sum]
  exact μ.sum_blocksFun

/-- The necessary inequality in the proof of Theorem 3.8, in a stronger form
allowing any set of rows, without assuming sorted margins.
-/
theorem IsZeroOne.rows_sum_le {A : ParameterMatrix μ ν} (hA : A.IsZeroOne)
    (s : Finset (Fin μ.length)) :
    ∑ i ∈ s, μ.blocksFun i ≤ ∑ j, min (ν.blocksFun j) s.card := by
  simp_rw [← A.row_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  apply le_min
  · rw [← A.col_sum j]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ s)
  · calc
      ∑ i ∈ s, A i j ≤ ∑ _i ∈ s, 1 := Finset.sum_le_sum (fun i _ => hA i j)
      _ = s.card := by simp

/-- The cells of a parameter matrix, including the internal coordinate of each cell. -/
abbrev Cell (A : ParameterMatrix μ ν) := Σ i : Fin μ.length, Σ j : Fin ν.length, Fin (A i j)

/-- Enumerate the cells row by row, as in Definition 3.9. -/
def rowEquiv (A : ParameterMatrix μ ν) : A.Cell ≃ Fin n :=
  (Equiv.sigmaCongrRight (fun i => finSigmaFinEquiv.trans (finCongr (A.row_sum i)))).trans
    μ.blocksFinEquiv

/-- Enumerate the cells column by column. -/
def columnEquiv (A : ParameterMatrix μ ν) : A.Cell ≃ Fin n :=
  ({ toFun := fun c => ⟨c.2.1, c.1, c.2.2⟩
     invFun := fun c => ⟨c.2.1, c.1, c.2.2⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl } : A.Cell ≃ A.transpose.Cell).trans
    ((Equiv.sigmaCongrRight (fun j => finSigmaFinEquiv.trans (finCongr (A.col_sum j)))).trans
      ν.blocksFinEquiv)

/-- The explicit row-major index from Definition 3.9, numbered from zero. -/
theorem rowEquiv_val (A : ParameterMatrix μ ν) (i j) (a : Fin (A i j)) :
    (A.rowEquiv ⟨i, j, a⟩).val = μ.sizeUpTo i +
      (∑ t : Fin j.val, A i (Fin.castLE j.isLt.le t)) + a.val := by
  change μ.sizeUpTo i + (finSigmaFinEquiv ⟨j, a⟩).val = _
  simp only [finSigmaFinEquiv_apply, Nat.add_assoc]

/-- The explicit column-major index from Definition 3.9, numbered from zero. -/
theorem columnEquiv_val (A : ParameterMatrix μ ν) (i j) (a : Fin (A i j)) :
    (A.columnEquiv ⟨i, j, a⟩).val = ν.sizeUpTo j +
      (∑ t : Fin i.val, A (Fin.castLE i.isLt.le t) j) + a.val := by
  change ν.sizeUpTo j + (finSigmaFinEquiv (n := fun i => A i j) ⟨i, a⟩).val = _
  simp only [finSigmaFinEquiv_apply, Nat.add_assoc]

/-- The permutation `w_A` following Remark 3.10. Its permutation matrix has
identity blocks at `(i,j;j,i)`, with the column-to-row convention of the thesis. -/
def permutation (A : ParameterMatrix μ ν) : Equiv.Perm (Fin n) :=
  A.columnEquiv.symm.trans A.rowEquiv

@[simp]
theorem permutation_columnEquiv (A : ParameterMatrix μ ν) (c : A.Cell) :
    A.permutation (A.columnEquiv c) = A.rowEquiv c := by simp [permutation]

@[simp]
theorem rowEquiv_index (A : ParameterMatrix μ ν) (c : A.Cell) :
    μ.index (A.rowEquiv c) = c.1 := by
  simp [rowEquiv, Composition.blocksFinEquiv, Composition.index_embedding]

@[simp]
theorem columnEquiv_index (A : ParameterMatrix μ ν) (c : A.Cell) :
    ν.index (A.columnEquiv c) = c.2.1 := by
  change ν.index (ν.embedding c.2.1 _) = c.2.1
  exact ν.index_embedding _ _

end ParameterMatrix

end FiniteGeneralLinear
