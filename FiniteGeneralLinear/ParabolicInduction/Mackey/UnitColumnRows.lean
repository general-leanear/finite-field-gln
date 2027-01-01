module

public import FiniteGeneralLinear.ParabolicInduction.Mackey.UnsplitCellActions
public import FiniteGeneralLinear.Modular.Determinant.ModularDeterminantCells

/-!
# Original rows meeting a one-dimensional Mackey column

If every row of a Bruhat table is unsplit, a column of size one contains
an entire original row of size one. The diagonal-cell section lifts that
row group into the column parabolics, acts trivially on the other columns,
and has central image in the column Levi. Conjugacy invariance of the
ambient determinant identifies its column determinant with the original
row determinant. These are the group and character identifications used
to trace a rank-one character back to the original cuspidal inducing data.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.ParameterMatrix

variable {F : Type*} [Field F] {n : ℕ} {μ ν : Composition n}
  (A : ParameterMatrix μ ν) (hA : ∀ i, ∃! j, 0 < A i j)

include hA in
/-- A row with a positive entry in a specified column has no positive
entries in any other column when the table is unsplit. -/
theorem column_eq_of_unsplit_row (i : Fin μ.length) (j : Fin ν.length)
    (hij : 0 < A i j) (l : Fin ν.length) (hil : 0 < A i l) : l = j := by
  obtain ⟨c, _, hc⟩ := hA i
  exact (hc l hil).trans (hc j hij).symm

include hA in
/-- A column of size one in an unsplit table contains an entire original
row of size one. -/
theorem exists_unit_row_of_unit_column (j : Fin ν.length) (hj : ν.blocksFun j = 1) :
    ∃ i : Fin μ.length, 0 < A i j ∧ μ.blocksFun i = 1 := by
  classical
  have hsum : ∑ i, A i j = 1 := (A.col_sum j).trans hj
  obtain ⟨i, _, hi⟩ := Finset.sum_pos_iff.mp (show 0 < ∑ i, A i j by omega)
  have hle : A i j ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun r => A r j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hone : A i j = 1 := by omega
  refine ⟨i, hi, ?_⟩
  rw [← A.row_sum i, Finset.sum_eq_single j]
  · exact hone
  · intro l _ hlj
    exact Nat.eq_zero_of_not_pos (fun hl => hlj (A.column_eq_of_unsplit_row hA i j hi l hl))
  · simp

/-- Restrict the unsplit row section to one original row and read it in
the explicit product of column parabolics. -/
def singleRowColumnSection (i : Fin μ.length) :
    GeneralLinear (μ.blocksFun i) F →*
      (∀ j, (A.columnDecomposition j).parabolic (F := F)) :=
  (A.columnQuotient.comp (A.rowSectionOfUnsplit hA)).comp
    (MonoidHom.mulSingle (fun i => GeneralLinear (μ.blocksFun i) F) i)

/-- The column section, returned to the original rows, acts only on the
selected row and gives its original matrix action. -/
theorem rowLevi_singleRowColumnSection (i : Fin μ.length)
    (g : GeneralLinear (μ.blocksFun i) F) :
    A.rowLevi (A.columnProductSection (A.singleRowColumnSection hA i g)) =
      Pi.mulSingle i g := by
  rw [A.rowLevi_eq_cellProjection_of_unsplit hA,
    ← A.columnQuotient_projection, A.columnQuotient_section]
  change A.rowGroupEquivOfUnsplit hA
    (A.cellSwap.symm (MonoidHom.piMap (fun j => (A.columnDecomposition j).projection)
      (A.columnQuotient (A.rowSectionOfUnsplit hA (Pi.mulSingle i g))))) = _
  rw [A.columnQuotient_projection, ← A.rowLevi_eq_cellProjection_of_unsplit hA,
    A.rowLevi_rowSectionOfUnsplit]

/-- A selected original row fixes all columns other than its unique
nonempty column. -/
theorem singleRowColumnSection_other_column (i : Fin μ.length) (j : Fin ν.length)
    (hij : 0 < A i j) (g : GeneralLinear (μ.blocksFun i) F)
    (l : Fin ν.length) (hl : l ≠ j) :
    (A.singleRowColumnSection hA i g l).val = 1 := by
  change A.columnLevi (A.rowSectionOfUnsplit hA (Pi.mulSingle i g)) l = 1
  apply A.rowSectionOfUnsplit_columnLevi_eq_one hA
  intro r hr
  have hri : r ≠ i := by
    intro he
    subst r
    exact hl (A.column_eq_of_unsplit_row hA i j hij l hr)
  simp [hri]

private theorem unit_degree_mul_comm {m : ℕ} (hm : m = 1)
    (g h : GeneralLinear m F) : g * h = h * g := by
  subst m
  apply Units.ext
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  simp [Matrix.mul_apply, hi, hj, mul_comm]

/-- When the selected row meets a unit column, its image is central in
the entire column Levi, not just in the column parabolics. -/
theorem singleRowColumnSection_central (i : Fin μ.length) (j : Fin ν.length)
    (hij : 0 < A i j) (hj : ν.blocksFun j = 1)
    (g : GeneralLinear (μ.blocksFun i) F) (l : LeviGroup (F := F) ν) :
    (fun c => (A.singleRowColumnSection hA i g c).val) * l =
      l * (fun c => (A.singleRowColumnSection hA i g c).val) := by
  funext c
  by_cases hc : c = j
  · subst c
    exact unit_degree_mul_comm hj _ _
  · change (A.singleRowColumnSection hA i g c).val * l c =
      l c * (A.singleRowColumnSection hA i g c).val
    rw [A.singleRowColumnSection_other_column hA i j hij g c hc, one_mul, mul_one]

variable {k : Type*} [Field k]

/-- The determinant character on the selected column pulls back to the
same determinant character on the original row. -/
theorem singleRowColumnSection_determinant (i : Fin μ.length) (j : Fin ν.length)
    (hij : 0 < A i j) (α : Fˣ →* kˣ) (g : GeneralLinear (μ.blocksFun i) F) :
    determinantCharacter α (ν.blocksFun j) (A.singleRowColumnSection hA i g j).val =
      determinantCharacter α (μ.blocksFun i) g := by
  have he := A.uniformDeterminantLeviCharacter_eq α
    (A.rowSectionOfUnsplit hA (Pi.mulSingle i g))
  rw [A.rowLevi_rowSectionOfUnsplit] at he
  have hr : uniformDeterminantLeviCharacter (BlockDecomposition.ofComposition μ) α
      (Pi.mulSingle i g) = determinantCharacter α (μ.blocksFun i) g := by
    change (∏ r, determinantCharacter α (μ.blocksFun r)
      (Pi.mulSingle (M := fun r => GeneralLinear (μ.blocksFun r) F) i g r)) = _
    rw [Finset.prod_eq_single i]
    · simp
    · intro r _ hr
      simp [hr]
    · simp
  rw [hr] at he
  change (∏ c, determinantCharacter α (ν.blocksFun c)
    (A.singleRowColumnSection hA i g c).val) = _ at he
  rw [Finset.prod_eq_single j] at he
  · exact he
  · intro c _ hc
    rw [A.singleRowColumnSection_other_column hA i j hij g c hc, map_one]
  · simp

end FiniteGeneralLinear.ParameterMatrix
