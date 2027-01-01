module

public import FiniteGeneralLinear.ParabolicInduction.Branching.CuspidalBranchingTerminal

/-! # The crossed contribution in Carmon's Chapter 5 construction

In the table `[a-b,b;b,0]`, the terminal row and column force their
nonzero cells to equal the corresponding terminal factors. The last
cell is the unique irreducible character of `GL₀`. Thus the actual
tabular sum has only the upper-left irreducible character left to sum.

## References

- Carmon2023, §5.1, branching tables (5.1)–(5.2), and Lemmas 5.2–5.4
(cuspidal Speh and Steinberg
  induction).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.CuspidalBranching

variable {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a)
  {F : Type*} [Field F] [Finite F]

/-- Irreducible characters on the four cells of the crossed branching table, allowing zero-sized
cells. -/
abbrev CrossedCharacters :=
  ∀ i j : Fin 2, IrreducibleCharacter ℂ (GeneralLinear ((crossedTable ha hb hba) i j) F)

/-- The three forced cells, with the upper-left cell still free. -/
def crossedFill (η : IrreducibleCharacter ℂ (GeneralLinear (a - b) F))
    (ρ σ : IrreducibleCharacter ℂ (GeneralLinear b F)) :
    CrossedCharacters ha hb hba (F := F) :=
  (piFinTwoEquiv _).symm ⟨(piFinTwoEquiv _).symm ⟨η, σ⟩,
    (piFinTwoEquiv _).symm ⟨ρ, trivialIrreducibleCharacter⟩⟩

omit [Finite F] in
@[simp] theorem crossedFill_zero_zero (η : IrreducibleCharacter ℂ (GeneralLinear (a - b) F))
    (ρ σ : IrreducibleCharacter ℂ (GeneralLinear b F)) :
    crossedFill ha hb hba η ρ σ 0 0 = η := rfl

omit [Finite F] in
@[simp] theorem crossedFill_zero_one (η : IrreducibleCharacter ℂ (GeneralLinear (a - b) F))
    (ρ σ : IrreducibleCharacter ℂ (GeneralLinear b F)) :
    crossedFill ha hb hba η ρ σ 0 1 = σ := rfl

omit [Finite F] in
@[simp] theorem crossedFill_one_zero (η : IrreducibleCharacter ℂ (GeneralLinear (a - b) F))
    (ρ σ : IrreducibleCharacter ℂ (GeneralLinear b F)) :
    crossedFill ha hb hba η ρ σ 1 0 = ρ := rfl

/-- Precisely the admissible arrays in the crossed table. -/
def crossedFillingEquiv (ρ σ : IrreducibleCharacter ℂ (GeneralLinear b F)) :
    {χ : CrossedCharacters ha hb hba (F := F) // χ 1 0 = ρ ∧ χ 0 1 = σ} ≃
      IrreducibleCharacter ℂ (GeneralLinear (a - b) F) where
  toFun χ := χ.val 0 0
  invFun η := ⟨crossedFill ha hb hba η ρ σ, rfl, rfl⟩
  left_inv χ := by
    apply Subtype.ext
    funext i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact χ.property.2.symm
    · exact χ.property.1.symm
    · exact IrreducibleCharacter.eq_of_subsingleton (G := GeneralLinear 0 F) _ _
  right_inv _ := rfl

variable (π τ : ∀ i : Fin 2,
  IrreducibleCharacter ℂ (GeneralLinear ((composition ha hb).blocksFun i) F))

/-- The product of row and column induction multiplicities contributed by one crossed-table
character family. -/
def crossedSummand (χ : CrossedCharacters ha hb hba (F := F)) : ℕ :=
  (∏ i : Fin 2, Module.finrank ℂ ((π i).representation.IntertwiningMap
    (((crossedTable ha hb hba).rowDecomposition i).induction
      (externalTensorFamily (fun j => (χ i j).representation))))) *
  (∏ j : Fin 2, Module.finrank ℂ ((τ j).representation.IntertwiningMap
    (((crossedTable ha hb hba).columnDecomposition j).induction
      (externalTensorFamily (fun i => (χ i j).representation)))))

theorem crossedSummand_eq_zero_of_other
    (χ : CrossedCharacters ha hb hba (F := F))
    (hχ : ¬ (χ 1 0 = π 1 ∧ χ 0 1 = τ 1)) :
    crossedSummand ha hb hba π τ χ = 0 := by
  classical
  have hrule := terminalRow_induction_multiplicity ha hb hba (π 1) (χ 1)
  have hcrule := terminalColumn_induction_multiplicity ha hb hba (τ 1) (fun i => χ i 1)
  rw [crossedSummand, Fin.prod_univ_two, Fin.prod_univ_two]
  erw [hrule, hcrule]
  by_cases hr : π 1 = χ 1 0
  · have hc : τ 1 ≠ χ 0 1 := fun he => hχ ⟨hr.symm, he.symm⟩
    erw [ite_eq_right hc]
    exact Nat.mul_zero _
  · erw [ite_eq_right hr]
    exact Nat.zero_mul _

theorem crossedSummand_fill
    (η : IrreducibleCharacter ℂ (GeneralLinear (a - b) F)) :
    crossedSummand ha hb hba π τ (crossedFill ha hb hba η (π 1) (τ 1)) =
      Module.finrank ℂ ((π 0).representation.IntertwiningMap
        (((crossedTable ha hb hba).rowDecomposition 0).induction
          (externalTensorFamily
            (fun j => (crossedFill ha hb hba η (π 1) (τ 1) 0 j).representation)))) *
      Module.finrank ℂ ((τ 0).representation.IntertwiningMap
        (((crossedTable ha hb hba).columnDecomposition 0).induction
          (externalTensorFamily
            (fun i => (crossedFill ha hb hba η (π 1) (τ 1) i 0).representation)))) := by
  classical
  have hrule := terminalRow_induction_multiplicity ha hb hba (π 1)
    (crossedFill ha hb hba η (π 1) (τ 1) 1)
  have hcrule := terminalColumn_induction_multiplicity ha hb hba (τ 1)
    (fun i => crossedFill ha hb hba η (π 1) (τ 1) i 1)
  rw [crossedSummand, Fin.prod_univ_two, Fin.prod_univ_two]
  erw [hrule, hcrule]
  erw [crossedFill_one_zero, crossedFill_zero_one]
  erw [ite_eq_left (Eq.refl (π 1)), ite_eq_left (Eq.refl (τ 1)), mul_one, mul_one]

/-- The surviving crossed table, evaluated without imposing any predecessor
condition on the two larger inducing factors.
-/
theorem crossed_tableContribution :
    tableContribution ha hb (crossedTable ha hb hba)
      (fun i => (π i).representation) (fun i => (τ i).representation) =
      ∑ η : IrreducibleCharacter ℂ (GeneralLinear (a - b) F),
        Module.finrank ℂ ((π 0).representation.IntertwiningMap
          (((crossedTable ha hb hba).rowDecomposition 0).induction
            (externalTensorFamily
              (fun j => (crossedFill ha hb hba η (π 1) (τ 1) 0 j).representation)))) *
        Module.finrank ℂ ((τ 0).representation.IntertwiningMap
          (((crossedTable ha hb hba).columnDecomposition 0).induction
            (externalTensorFamily
              (fun i => (crossedFill ha hb hba η (π 1) (τ 1) i 0).representation)))) := by
  classical
  let f := crossedSummand ha hb hba π τ
  let p := fun χ : CrossedCharacters ha hb hba (F := F) => χ 1 0 = π 1 ∧ χ 0 1 = τ 1
  change ∑ χ, f χ = _
  calc
    ∑ χ, f χ = ∑ χ ∈ Finset.univ.filter p, f χ := by
      symm
      apply Finset.sum_filter_of_ne
      intro χ _ hne
      by_contra hχ
      exact hne (crossedSummand_eq_zero_of_other ha hb hba π τ χ hχ)
    _ = ∑ χ : {χ // p χ}, f χ.val := Finset.sum_subtype _ (by simp) _
    _ = ∑ η : IrreducibleCharacter ℂ (GeneralLinear (a - b) F),
        f (crossedFill ha hb hba η (π 1) (τ 1)) := by
      exact Fintype.sum_equiv (crossedFillingEquiv ha hb hba (π 1) (τ 1)) _ _
        (fun χ => congrArg f
          (congrArg Subtype.val ((crossedFillingEquiv ha hb hba (π 1) (τ 1)).left_inv χ)).symm)
    _ = _ := Finset.sum_congr rfl (fun η _ => crossedSummand_fill ha hb hba π τ η)

end FiniteGeneralLinear.CuspidalBranching
