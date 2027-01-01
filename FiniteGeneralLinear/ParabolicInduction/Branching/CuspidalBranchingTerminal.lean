module

public import FiniteGeneralLinear.ParabolicInduction.Branching.CuspidalBranchingContributions
public import FiniteGeneralLinear.ParabolicInduction.Products.SingleBlockInduction
public import FiniteGeneralLinear.FiniteGroup.Representations.ScalarRepresentations

/-! # The terminal row of the crossed branching table

Its block sizes are `(b,0)`. The zero-sized cell contributes the trivial
character, and induction in this row is the representation in its sole
nonzero cell. This makes the terminal cuspidal comparison in (5.2) an
ordinary Schur comparison, with no assumed cell simplification.

## References

- Carmon2023, §5.1, branching tables (5.1)–(5.2), and Lemmas 5.2–5.4
(cuspidal Speh and Steinberg
  induction).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

namespace CuspidalBranching

variable {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a)
  {F : Type*} [Field F] [Finite F]

/-- The two-block decomposition of the final row of the crossed branching table. -/
abbrev terminalRow : BlockDecomposition b where
  length := 2
  size := (crossedTable ha hb hba) 1
  coordinates := finSigmaFinEquiv.trans (finCongr ((crossedTable ha hb hba).row_sum 1))

theorem terminalRow_active_card_le_one : (terminalRow ha hb hba).active.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  have hi' := ((terminalRow ha hb hba).mem_active i).mp hi
  have hj' := ((terminalRow ha hb hba).mem_active j).mp hj
  fin_cases i <;> fin_cases j <;> first | rfl | (change 0 < 0 at hi'; omega) |
    (change 0 < 0 at hj'; omega)

theorem terminalRow_coordinate (x : Fin b) :
    (terminalRow ha hb hba).coordinates ⟨0, x⟩ = x := by
  apply Fin.ext
  change (finSigmaFinEquiv (n := fun j : Fin 2 => (crossedTable ha hb hba) 1 j)
    ⟨(0 : Fin 2), x⟩).val = x.val
  rw [finSigmaFinEquiv_apply]
  simp

omit [Finite F] in
theorem terminalRow_embedding (d : (terminalRow ha hb hba).Levi (F := F)) :
    (terminalRow ha hb hba).embedding d = d 0 := by
  apply Units.ext
  ext x y
  erw [← terminalRow_coordinate ha hb hba x, ← terminalRow_coordinate ha hb hba y,
    BlockDecomposition.embedding_apply, Matrix.blockDiagonal'_apply_eq]
  rw [terminalRow_coordinate, terminalRow_coordinate]

omit [Finite F] in
theorem terminalRow_induction_character
    (χ : ∀ j, IrreducibleCharacter ℂ (GeneralLinear ((crossedTable ha hb hba) 1 j) F)) :
    Representation.character
      (V := InducedSpace (terminalRow ha hb hba).parabolic
        ((externalTensorFamily (fun j => (χ j).representation)).comp
          (terminalRow ha hb hba).projection))
      ((terminalRow ha hb hba).induction
      (externalTensorFamily (fun j => (χ j).representation))) = (χ 0).val := by
  let D := terminalRow ha hb hba
  let hd := terminalRow_active_card_le_one ha hb hba
  let e := D.embeddingEquiv (F := F) hd
  funext g
  rw [Representation.char_iso (D.inductionSingleBlockEquiv hd
    (externalTensorFamily (fun j => (χ j).representation)))]
  change (externalTensorFamily (fun j => (χ j).representation)).character (e.symm g) = _
  rw [externalTensorFamily_character]
  change (∏ j : Fin 2, (χ j).representation.character (e.symm g j)) = _
  rw [Fin.prod_univ_two, IrreducibleCharacter.representation_character,
    IrreducibleCharacter.representation_character]
  let : Subsingleton (GeneralLinear ((crossedTable ha hb hba) 1 1) F) := by
    change Subsingleton (GeneralLinear 0 F)
    infer_instance
  have hzero : (χ 1).val (e.symm g 1) = 1 := IrreducibleCharacter.apply_of_subsingleton _ _
  rw [hzero, mul_one]
  have he : e.symm g 0 = g := by
    exact (terminalRow_embedding ha hb hba (e.symm g)).symm.trans (e.apply_symm_apply g)
  rw [he]

open Classical in
theorem terminalRow_induction_multiplicity
    (ρ : IrreducibleCharacter ℂ (GeneralLinear b F))
    (χ : ∀ j, IrreducibleCharacter ℂ (GeneralLinear ((crossedTable ha hb hba) 1 j) F)) :
    Module.finrank ℂ (ρ.representation.IntertwiningMap
      ((terminalRow ha hb hba).induction (externalTensorFamily (fun j => (χ j).representation)))) =
      if ρ = χ 0 then 1 else 0 := by
  classical
  let χ₀ : IrreducibleCharacter ℂ (GeneralLinear b F) := χ 0
  change _ = if ρ = χ₀ then 1 else 0
  erw [finrank_intertwining_character_congr_right
    (U := Fin ρ.dimension → ℂ)
    (V := InducedSpace (terminalRow ha hb hba).parabolic
      ((externalTensorFamily (fun j => (χ j).representation)).comp
        (terminalRow ha hb hba).projection))
    (W := Fin χ₀.dimension → ℂ) ρ.representation _ χ₀.representation
    (by erw [terminalRow_induction_character, IrreducibleCharacter.representation_character]),
    finrank_intertwining_irreducible, IrreducibleCharacter.representation_equiv_iff]

/-- The two-block decomposition of the final column of the crossed branching table. -/
abbrev terminalColumn : BlockDecomposition b where
  length := 2
  size := fun i => (crossedTable ha hb hba) i 1
  coordinates := finSigmaFinEquiv.trans (finCongr ((crossedTable ha hb hba).col_sum 1))

theorem terminalColumn_active_card_le_one : (terminalColumn ha hb hba).active.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  have hi' := ((terminalColumn ha hb hba).mem_active i).mp hi
  have hj' := ((terminalColumn ha hb hba).mem_active j).mp hj
  fin_cases i <;> fin_cases j <;> first | rfl | (change 0 < 0 at hi'; omega) |
    (change 0 < 0 at hj'; omega)

theorem terminalColumn_coordinate (x : Fin b) :
    (terminalColumn ha hb hba).coordinates ⟨0, x⟩ = x := by
  apply Fin.ext
  change (finSigmaFinEquiv (n := fun j : Fin 2 => (crossedTable ha hb hba) j 1)
    ⟨(0 : Fin 2), x⟩).val = x.val
  rw [finSigmaFinEquiv_apply]
  simp

omit [Finite F] in
theorem terminalColumn_embedding (d : (terminalColumn ha hb hba).Levi (F := F)) :
    (terminalColumn ha hb hba).embedding d = d 0 := by
  apply Units.ext
  ext x y
  erw [← terminalColumn_coordinate ha hb hba x, ← terminalColumn_coordinate ha hb hba y,
    BlockDecomposition.embedding_apply, Matrix.blockDiagonal'_apply_eq]
  rw [terminalColumn_coordinate, terminalColumn_coordinate]

omit [Finite F] in
theorem terminalColumn_induction_character
    (χ : ∀ j, IrreducibleCharacter ℂ (GeneralLinear ((crossedTable ha hb hba) j 1) F)) :
    Representation.character
      (V := InducedSpace (terminalColumn ha hb hba).parabolic
        ((externalTensorFamily (fun j => (χ j).representation)).comp
          (terminalColumn ha hb hba).projection))
      ((terminalColumn ha hb hba).induction
      (externalTensorFamily (fun j => (χ j).representation))) = (χ 0).val := by
  let D := terminalColumn ha hb hba
  let hd := terminalColumn_active_card_le_one ha hb hba
  let e := D.embeddingEquiv (F := F) hd
  funext g
  rw [Representation.char_iso (D.inductionSingleBlockEquiv hd
    (externalTensorFamily (fun j => (χ j).representation)))]
  change (externalTensorFamily (fun j => (χ j).representation)).character (e.symm g) = _
  rw [externalTensorFamily_character]
  change (∏ j : Fin 2, (χ j).representation.character (e.symm g j)) = _
  rw [Fin.prod_univ_two, IrreducibleCharacter.representation_character,
    IrreducibleCharacter.representation_character]
  let : Subsingleton (GeneralLinear ((crossedTable ha hb hba) 1 1) F) := by
    change Subsingleton (GeneralLinear 0 F)
    infer_instance
  have hzero : (χ 1).val (e.symm g 1) = 1 := IrreducibleCharacter.apply_of_subsingleton _ _
  rw [hzero, mul_one]
  have he : e.symm g 0 = g := by
    exact (terminalColumn_embedding ha hb hba (e.symm g)).symm.trans (e.apply_symm_apply g)
  rw [he]

open Classical in
theorem terminalColumn_induction_multiplicity
    (ρ : IrreducibleCharacter ℂ (GeneralLinear b F))
    (χ : ∀ j, IrreducibleCharacter ℂ (GeneralLinear ((crossedTable ha hb hba) j 1) F)) :
    Module.finrank ℂ (ρ.representation.IntertwiningMap
      ((terminalColumn ha hb hba).induction
        (externalTensorFamily (fun j => (χ j).representation)))) =
      if ρ = χ 0 then 1 else 0 := by
  classical
  let χ₀ : IrreducibleCharacter ℂ (GeneralLinear b F) := χ 0
  change _ = if ρ = χ₀ then 1 else 0
  erw [finrank_intertwining_character_congr_right
    (U := Fin ρ.dimension → ℂ)
    (V := InducedSpace (terminalColumn ha hb hba).parabolic
      ((externalTensorFamily (fun j => (χ j).representation)).comp
        (terminalColumn ha hb hba).projection))
    (W := Fin χ₀.dimension → ℂ) ρ.representation _ χ₀.representation
    (by erw [terminalColumn_induction_character, IrreducibleCharacter.representation_character]),
    finrank_intertwining_irreducible, IrreducibleCharacter.representation_equiv_iff]

end CuspidalBranching

end FiniteGeneralLinear
