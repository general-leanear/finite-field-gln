module

public import FiniteGeneralLinear.ParabolicInduction.Support.SupportPartitions

/-!
# Symmetric irreducible tables and positive Mackey terms

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.ParameterMatrix

variable {F k : Type*} [Field F] [Finite F] [Field k] [CharZero k] [IsAlgClosed k]
  {n : ℕ} {μ : Composition n} {V : Fin μ.length → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, Module.Finite k (V i)]
  (π : ∀ i, Representation k (GeneralLinear (μ.blocksFun i) F) (V i))
  (A : ParameterMatrix μ μ)
  (χ : ∀ i j, IrreducibleCharacter k (GeneralLinear (A i j) F))

omit [Finite F] [CharZero k] [IsAlgClosed k] [∀ i, Module.Finite k (V i)] in
/-- For a symmetric table of degree-labelled irreducibles, column and row
induction multiplicities agree.
-/
theorem column_multiplicity_eq_row_of_symmetric_classes
    (hχ : ∀ i j, (⟨A i j, χ i j⟩ : GeneralLinearIrreducible F k) = ⟨A j i, χ j i⟩)
    (j : Fin μ.length) :
    Module.finrank k ((π j).IntertwiningMap
      ((A.columnDecomposition j).induction
        (externalTensorFamily (fun i => (χ i j).representation)))) =
    Module.finrank k ((π j).IntertwiningMap
      ((A.rowDecomposition j).induction
        (externalTensorFamily (fun i => (χ j i).representation)))) := by
  have hA : A.transpose = A := by
    apply ParameterMatrix.ext
    funext i j
    exact congrArg Sigma.fst (hχ j i)
  have he : HEq (fun i j => χ j i) χ := by
    apply Function.hfunext rfl
    intro i i' hi
    cases hi
    apply Function.hfunext rfl
    intro j j' hj
    cases hj
    exact (Sigma.mk.inj (hχ j i)).2
  let T := Σ B : ParameterMatrix μ μ,
    ∀ i j, IrreducibleCharacter k (GeneralLinear (B i j) F)
  have ht : (⟨A.transpose, fun i j => χ j i⟩ : T) = ⟨A, χ⟩ := Sigma.ext hA he
  let f : T → ℕ := fun t => Module.finrank k ((π j).IntertwiningMap
    ((t.1.rowDecomposition j).induction
      (externalTensorFamily (fun i => (t.2 j i).representation))))
  change f ⟨A.transpose, fun i j => χ j i⟩ = f ⟨A, χ⟩
  exact congrArg f ht

/-- An occurring table contributes a positive Mackey term. -/
theorem finrank_cell_ne_zero_of_occurrences
    (hrow : ∀ i, Module.finrank k ((π i).IntertwiningMap
      ((A.rowDecomposition i).induction
        (externalTensorFamily (fun j => (χ i j).representation)))) ≠ 0)
    (hcol : ∀ j, Module.finrank k ((π j).IntertwiningMap
      ((A.columnDecomposition j).induction
        (externalTensorFamily (fun i => (χ i j).representation)))) ≠ 0) :
    Module.finrank k (Representation.IntertwiningMap
      (A.columnCellJacquet (externalTensorFamily π))
      (A.rowCellJacquet (externalTensorFamily π))) ≠ 0 := by
  classical
  rw [finrank_intertwining_eq_sum_multiplicities,
    ← Equiv.sum_comp IrreducibleCharacter.tensorMatrixEquiv
      (fun χ => multiplicity χ (A.columnCellJacquet (externalTensorFamily π)) *
        multiplicity χ (A.rowCellJacquet (externalTensorFamily π)))]
  apply Nat.ne_of_gt
  apply lt_of_lt_of_le _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ χ))
  rw [A.column_cell_multiplicity, A.row_cell_multiplicity]
  exact Nat.mul_pos (Finset.prod_pos (fun j _ => Nat.pos_of_ne_zero (hcol j)))
    (Finset.prod_pos (fun i _ => Nat.pos_of_ne_zero (hrow i)))

end FiniteGeneralLinear.ParameterMatrix
