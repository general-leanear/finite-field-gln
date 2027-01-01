module

public import FiniteGeneralLinear.ParabolicInduction.Branching.CuspidalBranchingTables
public import FiniteGeneralLinear.ParabolicInduction.Mackey.MatchingJacquet

/-! # The diagonal contribution in the Chapter 5 branching calculation

Translate the actual tabular sum into its cell-Jacquet form. The diagonal
table is the identity matching, so its contribution is the product of
the intertwining dimensions of the corresponding inducing factors.
In particular its contribution to the norm of an irreducible product is one.

## References

- Carmon2023, §5.1, branching tables (5.1)–(5.2), and Lemmas 5.2–5.4
(cuspidal Speh and Steinberg
  induction).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F : Type*} [Field F] [Finite F]

omit [Finite F] in
theorem generalLinearFamily_character_transport {I : Type*} {s : I → ℕ} {V : I → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ (GeneralLinear (s i) F) (V i)) (i j : I) (h : j = i) :
    Representation.character ((ρ j).comp (generalLinearCongr (congrArg s h).symm).toMonoidHom) =
      (ρ i).character := by
  subst j
  rfl

namespace CuspidalBranching

variable {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
  {V W : Fin (composition ha hb).length → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, Module.Finite ℂ (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] [∀ i, Module.Finite ℂ (W i)]
  (π : ∀ i, Representation ℂ (GeneralLinear ((composition ha hb).blocksFun i) F) (V i))
  (τ : ∀ i, Representation ℂ (GeneralLinear ((composition ha hb).blocksFun i) F) (W i))

theorem tableContribution_eq_cell
    (A : ParameterMatrix (composition ha hb) (composition ha hb)) :
    tableContribution ha hb A π τ = Module.finrank ℂ (Representation.IntertwiningMap
      (A.columnCellJacquet (externalTensorFamily τ))
      (A.rowCellJacquet (externalTensorFamily π))) := by
  classical
  rw [finrank_intertwining_eq_sum_multiplicities,
    ← Equiv.sum_comp IrreducibleCharacter.tensorMatrixEquiv]
  apply Finset.sum_congr rfl
  intro χ _
  rw [A.column_cell_multiplicity, A.row_cell_multiplicity]
  exact Nat.mul_comm _ _

theorem diagonal_tableContribution :
    tableContribution ha hb (ParameterMatrix.diagonal (composition ha hb)) π τ =
      ∏ i, Module.finrank ℂ ((π i).IntertwiningMap (τ i)) := by
  let μ := composition ha hb
  let hA := ParameterMatrix.diagonal_isMatching μ
  rw [tableContribution_eq_cell ha hb π τ, hA.finrank_matching_jacquet π τ]
  apply Finset.prod_congr rfl
  intro i _
  apply finrank_intertwining_character_congr_right (π i) _ _
  exact generalLinearFamily_character_transport τ i (hA.equiv i)
    (by rw [ParameterMatrix.diagonal_equiv]; rfl)

variable [∀ i, Representation.IsIrreducible (π i)]

theorem diagonal_tableContribution_self :
    tableContribution ha hb (ParameterMatrix.diagonal (composition ha hb)) π π = 1 := by
  rw [diagonal_tableContribution]
  exact Finset.prod_eq_one (fun i _ =>
    Representation.IsIrreducible.finrank_intertwiningMap_self (π i))

end CuspidalBranching

end FiniteGeneralLinear
