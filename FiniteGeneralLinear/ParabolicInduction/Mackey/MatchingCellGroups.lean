module

public import FiniteGeneralLinear.ParabolicInduction.Mackey.CuspidalCells
public import FiniteGeneralLinear.ParabolicInduction.Mackey.UnsplitRows
public import FiniteGeneralLinear.ParabolicInduction.Blocks.GeneralLinearCongr

/-!
# The Levi groups of a matching matrix

When only one cell survives in every row and column, the cell Levi is the row
Levi and also the column Levi. The resulting identification permutes blocks and
transports their equal degrees, without any further automorphism of a block.

## References

- Carmon2023, Theorems 3.15 and 3.18 (tabular multiplicity and
cuspidal intertwiners);
  Math738Lectures, Chapter 4, sections on parabolic induction and cuspidal representations.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.ParameterMatrix.IsMatching

variable {n : ℕ} {μ ν : Composition n} {A : ParameterMatrix μ ν} (hA : A.IsMatching)

/-- Transpose exchanges the matching rows and columns. -/
theorem transpose (hA : A.IsMatching) : A.transpose.IsMatching := ⟨hA.column, hA.row⟩

theorem row_active_card (hA : A.IsMatching) (i) : (A.rowDecomposition i).active.card = 1 :=
  ((A.rowDecomposition i).active_card_eq_one_iff).mpr (hA.row i)

theorem column_active_card (hA : A.IsMatching) (j) : (A.columnDecomposition j).active.card = 1 :=
  ((A.columnDecomposition j).active_card_eq_one_iff).mpr (hA.column j)

/-- Coordinates in the only nonempty row cell have no preceding offset. -/
theorem row_coordinate (i) (a : Fin (A i (hA.equiv i))) :
    (A.rowDecomposition i).coordinates ⟨hA.equiv i, a⟩ = Fin.cast (hA.entry_eq_row i) a := by
  apply Fin.ext
  change (finSigmaFinEquiv ⟨hA.equiv i, a⟩).val = a.val
  rw [finSigmaFinEquiv_apply]
  have hz : ∑ t : Fin (hA.equiv i).val, A i (Fin.castLE (hA.equiv i).isLt.le t) = 0 := by
    apply Finset.sum_eq_zero
    intro t _
    apply hA.entry_eq_zero
    intro he
    have hval := congrArg Fin.val he
    have ht := t.isLt
    simp only [Fin.val_castLE] at hval
    omega
  rw [hz, zero_add]

variable {F : Type*} [Field F]

/-- The one positive row block is the original matrix, with its degree transported. -/
theorem row_embedding (i) (d : (A.rowDecomposition i).Levi (F := F)) :
    (A.rowDecomposition i).embedding d =
      generalLinearCongr (hA.entry_eq_row i) (d (hA.equiv i)) := by
  apply Units.ext
  ext x y
  obtain ⟨a, rfl⟩ := (finCongr (hA.entry_eq_row i)).surjective x
  obtain ⟨b, rfl⟩ := (finCongr (hA.entry_eq_row i)).surjective y
  change ((A.rowDecomposition i).embedding d).val
    (Fin.cast (hA.entry_eq_row i) a) (Fin.cast (hA.entry_eq_row i) b) = _
  rw [← hA.row_coordinate, ← hA.row_coordinate, (A.rowDecomposition i).embedding_apply,
    Matrix.blockDiagonal'_apply_eq]
  exact (generalLinearCongr_apply _ _ a b).symm

/-- The column degree of a positive cell agrees with its row degree. -/
theorem entry_eq_col (i) : A i (hA.equiv i) = ν.blocksFun (hA.equiv i) :=
  (hA.entry_eq_row i).trans (hA.degree_eq i)

/-- The positive column cell also starts at coordinate zero. -/
theorem column_coordinate (i) (a : Fin (A i (hA.equiv i))) :
    (A.columnDecomposition (hA.equiv i)).coordinates ⟨i, a⟩ = Fin.cast (hA.entry_eq_col i) a := by
  apply Fin.ext
  change (finSigmaFinEquiv (n := fun j => A j (hA.equiv i)) ⟨i, a⟩).val = a.val
  rw [finSigmaFinEquiv_apply]
  have hz : ∑ t : Fin i.val, A (Fin.castLE i.isLt.le t) (hA.equiv i) = 0 := by
    apply Finset.sum_eq_zero
    intro t _
    apply hA.entry_eq_zero
    intro he
    have hval := congrArg Fin.val (hA.equiv.injective he)
    have ht := t.isLt
    simp only [Fin.val_castLE] at hval
    omega
  rw [hz, zero_add]

/-- The column block is the same surviving cell matrix. -/
theorem column_embedding (i) (d : (A.columnDecomposition (hA.equiv i)).Levi (F := F)) :
    (A.columnDecomposition (hA.equiv i)).embedding d =
      generalLinearCongr (hA.entry_eq_col i) (d i) := by
  apply Units.ext
  ext x y
  obtain ⟨a, rfl⟩ := (finCongr (hA.entry_eq_col i)).surjective x
  obtain ⟨b, rfl⟩ := (finCongr (hA.entry_eq_col i)).surjective y
  change ((A.columnDecomposition (hA.equiv i)).embedding d).val
    (Fin.cast (hA.entry_eq_col i) a) (Fin.cast (hA.entry_eq_col i) b) = _
  erw [← hA.column_coordinate, ← hA.column_coordinate,
    (A.columnDecomposition (hA.equiv i)).embedding_apply,
    Matrix.blockDiagonal'_apply_eq]
  exact (generalLinearCongr_apply _ _ a b).symm

/-- The cell Levi is the row Levi once the empty cells have been removed. -/
def rowGroupEquiv : (∀ i j, GeneralLinear (A i j) F) ≃* LeviGroup (F := F) μ :=
  A.rowGroupEquivOfUnsplit hA.row

@[simp]
theorem rowGroupEquiv_apply (d : (∀ i j, GeneralLinear (A i j) F)) (i) :
    hA.rowGroupEquiv d i = (A.rowDecomposition i).embedding (d i) := rfl

/-- Identifying the cell Levi by rows identifies its column blocks by the matching. -/
theorem column_embedding_eq_row (d : (∀ i j, GeneralLinear (A i j) F)) (i) :
    (A.columnDecomposition (hA.equiv i)).embedding (fun j => d j (hA.equiv i)) =
      generalLinearCongr (hA.degree_eq i) (hA.rowGroupEquiv d i) := by
  erw [hA.column_embedding, hA.rowGroupEquiv_apply, hA.row_embedding]
  have he := generalLinearCongr_trans (F := F) (hA.entry_eq_row i) (hA.degree_eq i)
  exact congrArg (fun e => e (d i (hA.equiv i))) he.symm

end FiniteGeneralLinear.ParameterMatrix.IsMatching
