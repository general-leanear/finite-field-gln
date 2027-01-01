module

public import FiniteGeneralLinear.ParabolicInduction.Branching.CuspidalBranchingCrossed

/-! # The intertwining identity used in the Speh
induction

Evaluating both surviving tables gives the diagonal Schur term plus
the sum over possible predecessors in the crossed table. This is the
tabular calculation in Carmon's Section 5.1, before imposing the
inductive predecessor property.

## References

- Carmon2023, §5.1, branching tables (5.1)–(5.2), and Lemmas 5.2–5.4
(cuspidal Speh and Steinberg
  induction).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

/-- Consecutive coordinates on the cells of a row or column. -/
abbrev consecutiveCellDecomposition {n l : ℕ} (s : Fin l → ℕ) (hs : ∑ i, s i = n) :
    BlockDecomposition n where
  length := l
  size := s
  coordinates := finSigmaFinEquiv.trans (finCongr hs)

/-- Equal ordered cell sizes and equal cell characters give equal characters
of their inductions in consecutive coordinates. Zero-sized cells are allowed.
-/
theorem consecutiveCellInduction_character_congr
    {F : Type*} [Field F] {n l : ℕ} {s t : Fin l → ℕ}
    (hs : ∑ i, s i = n) (ht : ∑ i, t i = n) (hst : s = t)
    (χ : ∀ i, IrreducibleCharacter ℂ (GeneralLinear (s i) F))
    (η : ∀ i, IrreducibleCharacter ℂ (GeneralLinear (t i) F))
    (hχη : ∀ i, HEq (χ i) (η i)) :
    Representation.character
      (V := InducedSpace (consecutiveCellDecomposition s hs).parabolic
        ((externalTensorFamily (fun i => (χ i).representation)).comp
          (consecutiveCellDecomposition s hs).projection))
      ((consecutiveCellDecomposition s hs).induction
        (externalTensorFamily (fun i => (χ i).representation))) =
    Representation.character
      (V := InducedSpace (consecutiveCellDecomposition t ht).parabolic
        ((externalTensorFamily (fun i => (η i).representation)).comp
          (consecutiveCellDecomposition t ht).projection))
      ((consecutiveCellDecomposition t ht).induction
        (externalTensorFamily (fun i => (η i).representation))) := by
  subst t
  have he : χ = η := funext (fun i => eq_of_heq (hχη i))
  subst η
  rfl

namespace CuspidalBranching

variable {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a)
  {F : Type*} [Field F] [Finite F]

/-- The function space for induction from the two predecessor cells. -/
abbrev PredecessorSpace (η : IrreducibleCharacter ℂ (GeneralLinear (a - b) F))
    (ρ : IrreducibleCharacter ℂ (GeneralLinear b F)) :=
  InducedSpace ((crossedTable ha hb hba).rowDecomposition 0).parabolic
    ((externalTensorFamily
      (fun j => (crossedFill ha hb hba η ρ ρ 0 j).representation)).comp
      ((crossedTable ha hb hba).rowDecomposition 0).projection)

/-- Induction from the two consecutive cells of sizes `a-b` and `b`. -/
abbrev predecessorInduction (η : IrreducibleCharacter ℂ (GeneralLinear (a - b) F))
    (ρ : IrreducibleCharacter ℂ (GeneralLinear b F)) :
    Representation ℂ (GeneralLinear a F) (PredecessorSpace ha hb hba η ρ) :=
  ((crossedTable ha hb hba).rowDecomposition 0).induction
    (externalTensorFamily (fun j => (crossedFill ha hb hba η ρ ρ 0 j).representation))

omit [Finite F] in
theorem crossed_column_induction_character
    (η : IrreducibleCharacter ℂ (GeneralLinear (a - b) F))
    (ρ σ : IrreducibleCharacter ℂ (GeneralLinear b F)) :
    Representation.character
      (V := InducedSpace ((crossedTable ha hb hba).columnDecomposition 0).parabolic
        ((externalTensorFamily
          (fun i => (crossedFill ha hb hba η ρ σ i 0).representation)).comp
          ((crossedTable ha hb hba).columnDecomposition 0).projection))
      (((crossedTable ha hb hba).columnDecomposition 0).induction
      (externalTensorFamily (fun i => (crossedFill ha hb hba η ρ σ i 0).representation))) =
      Representation.character
        (V := InducedSpace ((crossedTable ha hb hba).rowDecomposition 0).parabolic
          ((externalTensorFamily
            (fun j => (crossedFill ha hb hba η ρ ρ 0 j).representation)).comp
            ((crossedTable ha hb hba).rowDecomposition 0).projection))
        (predecessorInduction ha hb hba η ρ) := by
  apply consecutiveCellInduction_character_congr
  · funext i
    fin_cases i <;> rfl
  · intro i
    fin_cases i <;> rfl

variable (π τ : ∀ i : Fin 2,
  IrreducibleCharacter ℂ (GeneralLinear ((composition ha hb).blocksFun i) F))

theorem crossed_tableContribution_eq_predecessors :
    tableContribution ha hb (crossedTable ha hb hba)
      (fun i => (π i).representation) (fun i => (τ i).representation) =
      ∑ η : IrreducibleCharacter ℂ (GeneralLinear (a - b) F),
        Module.finrank ℂ ((π 0).representation.IntertwiningMap
          (predecessorInduction ha hb hba η (τ 1))) *
        Module.finrank ℂ ((τ 0).representation.IntertwiningMap
          (predecessorInduction ha hb hba η (π 1))) := by
  rw [crossed_tableContribution]
  apply Finset.sum_congr rfl
  intro η _
  congr 1
  let M := InducedSpace ((crossedTable ha hb hba).columnDecomposition 0).parabolic
    ((externalTensorFamily
      (fun i => (crossedFill ha hb hba η (π 1) (τ 1) i 0).representation)).comp
      ((crossedTable ha hb hba).columnDecomposition 0).projection)
  let M' := InducedSpace ((crossedTable ha hb hba).rowDecomposition 0).parabolic
    ((externalTensorFamily
      (fun j => (crossedFill ha hb hba η (π 1) (π 1) 0 j).representation)).comp
      ((crossedTable ha hb hba).rowDecomposition 0).projection)
  let := Fintype.ofFinite (GeneralLinear ((composition ha hb).blocksFun 0) F)
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup ℂ
  let : Module ℂ M := M.module
  let : AddCommGroup M' := Module.addCommMonoidToAddCommGroup ℂ
  let : Module ℂ M' := M'.module
  let hM : Module.Finite ℂ M :=
    Module.Finite.of_injective (Submodule.subtype _) Subtype.val_injective
  let hM' : Module.Finite ℂ M' :=
    Module.Finite.of_injective (Submodule.subtype _) Subtype.val_injective
  exact @finrank_intertwining_character_congr_right
    ℂ (GeneralLinear ((composition ha hb).blocksFun 0) F) (Fin (τ 0).dimension → ℂ) M M'
    _ _ _ _ _ _ _ _ _ hM _ _ hM'
    (τ 0).representation
    (((crossedTable ha hb hba).columnDecomposition 0).induction
      (externalTensorFamily
        (fun i => (crossedFill ha hb hba η (π 1) (τ 1) i 0).representation)))
    (predecessorInduction ha hb hba η (π 1))
    (crossed_column_induction_character ha hb hba η (π 1) (τ 1))

open Classical in
/-- The full branching identity, obtained from the actual tabular formula. -/
theorem parabolic_intertwining_eq_predecessors (hc : IsCuspidal (π 1).representation) :
    Module.finrank ℂ ((parabolicProduct (composition ha hb)
      (fun i => (π i).representation)).IntertwiningMap
        (parabolicProduct (composition ha hb) (fun i => (τ i).representation))) =
      (if π 0 = τ 0 then 1 else 0) * (if π 1 = τ 1 then 1 else 0) +
        ∑ η : IrreducibleCharacter ℂ (GeneralLinear (a - b) F),
          Module.finrank ℂ ((π 0).representation.IntertwiningMap
            (predecessorInduction ha hb hba η (τ 1))) *
          Module.finrank ℂ ((τ 0).representation.IntertwiningMap
            (predecessorInduction ha hb hba η (π 1))) := by
  classical
  rw [parabolic_intertwining_two_tables ha hb (fun i => (π i).representation)
    (fun i => (τ i).representation) hba hc]
  apply congrArg₂ Nat.add
  · calc
      _ = ∏ i : Fin 2, Module.finrank ℂ
          ((π i).representation.IntertwiningMap (τ i).representation) :=
        diagonal_tableContribution ha hb (fun i => (π i).representation)
          (fun i => (τ i).representation)
      _ = _ := by
        rw [Fin.prod_univ_two, finrank_intertwining_irreducible,
          IrreducibleCharacter.representation_equiv_iff, finrank_intertwining_irreducible,
          IrreducibleCharacter.representation_equiv_iff]
  · exact crossed_tableContribution_eq_predecessors ha hb hba π τ

theorem parabolic_finrank_end_eq_predecessors (hc : IsCuspidal (π 1).representation) :
    Module.finrank ℂ ((parabolicProduct (composition ha hb)
      (fun i => (π i).representation)).IntertwiningMap
        (parabolicProduct (composition ha hb) (fun i => (π i).representation))) =
      1 + ∑ η : IrreducibleCharacter ℂ (GeneralLinear (a - b) F),
        Module.finrank ℂ ((π 0).representation.IntertwiningMap
          (predecessorInduction ha hb hba η (π 1))) ^ 2 := by
  rw [parabolic_intertwining_eq_predecessors ha hb hba π π hc]
  simp only [ite_true, one_mul, pow_two]

end CuspidalBranching

end FiniteGeneralLinear
