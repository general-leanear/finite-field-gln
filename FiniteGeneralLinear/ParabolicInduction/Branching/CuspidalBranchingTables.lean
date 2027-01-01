module

public import FiniteGeneralLinear.ParabolicInduction.Mackey.CuspidalCells
public import FiniteGeneralLinear.ParabolicInduction.Bruhat.DiagonalParameterMatrix
public import FiniteGeneralLinear.ParabolicInduction.Blocks.TwoBlockComposition
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The two tables in the cuspidal branching calculation

For block sizes `(a,b)`, with the terminal factor cuspidal, the only
tables surviving the tabular formula are `[a,0;0,b]` and `[a-b,b;b,0]`.
Every other table splits the cuspidal row into two nonempty cells.
These are the two possibilities in (5.2) and in the inductive step of
Carmon's Section 5.1.

## References

- Carmon2023, §5.1, branching tables (5.1)–(5.2), and Lemmas 5.2–5.4
(cuspidal Speh and Steinberg
  induction).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.CuspidalBranching

variable {a b : ℕ} (ha : 0 < a) (hb : 0 < b)

/-- The two-part composition `[a, b]` used for cuspidal branching, with both parts positive. -/
abbrev composition : Composition (a + b) where
  blocks := [a, b]
  blocks_pos := by simpa using And.intro ha hb
  blocks_sum := by simp

/-- The branching parameter matrix with rows `[a - b, b]` and `[b, 0]`. -/
abbrev crossedTable (hba : b ≤ a) : ParameterMatrix (composition ha hb) (composition ha hb) where
  entries i j := match i.val, j.val with
    | 0, 0 => a - b
    | 0, _ => b
    | _, 0 => b
    | _, _ => 0
  row_sum i := by
    change (∑ j : Fin 2, match i.val, j.val with
      | 0, 0 => a - b
      | 0, _ => b
      | _, 0 => b
      | _, _ => 0) = _
    rw [Fin.sum_univ_two]
    fin_cases i <;> norm_num [composition, Composition.blocksFun, Nat.sub_add_cancel hba]
  col_sum j := by
    change (∑ i : Fin 2, match i.val, j.val with
      | 0, 0 => a - b
      | 0, _ => b
      | _, 0 => b
      | _, _ => 0) = _
    rw [Fin.sum_univ_two]
    fin_cases j <;> norm_num [composition, Composition.blocksFun, Nat.sub_add_cancel hba]

theorem diagonal_ne_crossed (hba : b ≤ a) :
    ParameterMatrix.diagonal (composition ha hb) ≠ crossedTable ha hb hba := by
  intro he
  have hh := congrArg (fun A : ParameterMatrix (composition ha hb) (composition ha hb) =>
    A 1 1) he
  change b = 0 at hh
  omega

variable (A : ParameterMatrix (composition ha hb) (composition ha hb))

theorem row_zero_sum : A 0 0 + A 0 1 = a := by
  have he := A.row_sum 0
  change (∑ j : Fin 2, A 0 j) = a at he
  rwa [Fin.sum_univ_two] at he

theorem row_one_sum : A 1 0 + A 1 1 = b := by
  have he := A.row_sum 1
  change (∑ j : Fin 2, A 1 j) = b at he
  rwa [Fin.sum_univ_two] at he

theorem col_zero_sum : A 0 0 + A 1 0 = a := by
  have he := A.col_sum 0
  change (∑ i : Fin 2, A i 0) = a at he
  rwa [Fin.sum_univ_two] at he

theorem col_one_sum : A 0 1 + A 1 1 = b := by
  have he := A.col_sum 1
  change (∑ i : Fin 2, A i 1) = b at he
  rwa [Fin.sum_univ_two] at he

theorem table_eq_diagonal_of_bottom_left_zero (hA : A 1 0 = 0) :
    A = ParameterMatrix.diagonal (composition ha hb) := by
  have hr₀ := row_zero_sum ha hb A
  have hr₁ := row_one_sum ha hb A
  have hc₀ := col_zero_sum ha hb A
  have hc₁ := col_one_sum ha hb A
  apply ParameterMatrix.ext
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp only [ParameterMatrix.diagonal_apply, composition,
      Composition.blocksFun, List.get_eq_getElem] <;>
    norm_num <;> omega

theorem table_eq_crossed_of_bottom_right_zero (hba : b ≤ a) (hA : A 1 1 = 0) :
    A = crossedTable ha hb hba := by
  have hr₀ := row_zero_sum ha hb A
  have hr₁ := row_one_sum ha hb A
  have hc₀ := col_zero_sum ha hb A
  have hc₁ := col_one_sum ha hb A
  apply ParameterMatrix.ext
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num <;> omega

theorem bottom_row_pos_of_other (hba : b ≤ a)
    (hd : A ≠ ParameterMatrix.diagonal (composition ha hb))
    (hc : A ≠ crossedTable ha hb hba) : 0 < A 1 0 ∧ 0 < A 1 1 :=
  ⟨Nat.pos_of_ne_zero (fun hz => hd (table_eq_diagonal_of_bottom_left_zero ha hb A hz)),
    Nat.pos_of_ne_zero (fun hz => hc (table_eq_crossed_of_bottom_right_zero ha hb A hba hz))⟩

theorem bottom_row_active_card_of_other (hba : b ≤ a)
    (hd : A ≠ ParameterMatrix.diagonal (composition ha hb))
    (hc : A ≠ crossedTable ha hb hba) : (A.rowDecomposition 1).active.card = 2 := by
  obtain ⟨h₀, h₁⟩ := bottom_row_pos_of_other ha hb A hba hd hc
  have he : (A.rowDecomposition 1).active = Finset.univ := by
    ext i
    constructor
    · intro _; exact Finset.mem_univ i
    · intro _
      apply ((A.rowDecomposition 1).mem_active i).mpr
      change 0 < A 1 i
      fin_cases i
      · exact h₀
      · exact h₁
  rw [he, Finset.card_univ]
  rfl

variable {F : Type*} [Field F] [Finite F]
  {V W : Fin (composition ha hb).length → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, Module.Finite ℂ (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] [∀ i, Module.Finite ℂ (W i)]
  (π : ∀ i, Representation ℂ (GeneralLinear ((composition ha hb).blocksFun i) F) (V i))
  (τ : ∀ i, Representation ℂ (GeneralLinear ((composition ha hb).blocksFun i) F) (W i))

/-- Sum the products of row and column intertwining dimensions over all irreducible characters of
the cells. -/
def tableContribution : ℕ :=
  ∑ χ : ∀ i j, IrreducibleCharacter ℂ (GeneralLinear (A i j) F),
    (∏ i, Module.finrank ℂ ((π i).IntertwiningMap ((A.rowDecomposition i).induction
      (externalTensorFamily (fun j => (χ i j).representation))))) *
    (∏ j, Module.finrank ℂ ((τ j).IntertwiningMap ((A.columnDecomposition j).induction
      (externalTensorFamily (fun i => (χ i j).representation)))))

omit [∀ i, Module.Finite ℂ (V i)] [∀ i, Module.Finite ℂ (W i)] in
theorem tableContribution_eq_zero_of_other (hba : b ≤ a)
    (hπ : IsCuspidal (π 1)) (hd : A ≠ ParameterMatrix.diagonal (composition ha hb))
    (hc : A ≠ crossedTable ha hb hba) : tableContribution ha hb A π τ = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro χ _
  have hz := (A.rowDecomposition 1).finrank_intertwining_induction_eq_zero (π 1) hπ
    (by rw [bottom_row_active_card_of_other ha hb A hba hd hc]; decide)
    (externalTensorFamily (fun j => (χ 1 j).representation))
  rw [Finset.prod_eq_zero (Finset.mem_univ (1 : Fin (composition ha hb).length)) hz, zero_mul]

/-- The source's full two-table reduction. The noncuspidal factor may be
arbitrary; neither of the two surviving table contributions is assumed.
-/
theorem parabolic_intertwining_two_tables (hba : b ≤ a) (hπ : IsCuspidal (π 1)) :
    Module.finrank ℂ ((parabolicProduct (composition ha hb) π).IntertwiningMap
      (parabolicProduct (composition ha hb) τ)) =
      tableContribution ha hb (ParameterMatrix.diagonal (composition ha hb)) π τ +
        tableContribution ha hb (crossedTable ha hb hba) π τ := by
  classical
  rw [parabolic_tabular_multiplicity]
  change (∑ B : ParameterMatrix (composition ha hb) (composition ha hb),
    tableContribution ha hb B π τ) = _
  rw [← Finset.sum_subset (Finset.subset_univ
    ({ParameterMatrix.diagonal (composition ha hb), crossedTable ha hb hba} :
      Finset (ParameterMatrix (composition ha hb) (composition ha hb))))]
  · simp [diagonal_ne_crossed ha hb hba]
  · intro B _ hB
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hB
    exact tableContribution_eq_zero_of_other ha hb B π τ hba hπ hB.1 hB.2

end FiniteGeneralLinear.CuspidalBranching
