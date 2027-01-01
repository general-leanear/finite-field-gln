module

public import FiniteGeneralLinear.ParabolicInduction.Mackey.TabularFormula
public import FiniteGeneralLinear.FiniteGroup.Constituents.CommonConstituentExistence

/-! # A common constituent supplied by a tabular summand

The row and column occurrences in one actual parameter matrix give a
positive summand in Carmon's tabular formula. Thus the two parabolic
products have a common irreducible constituent.

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F K : Type*} [Field F] [Finite F] [Field K] [CharZero K] [IsAlgClosed K]
  {n : ℕ} (μ ν : Composition n)
  {V : Fin μ.length → Type*} {W : Fin ν.length → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)]
  [∀ j, AddCommGroup (W j)] [∀ j, Module K (W j)] [∀ j, Module.Finite K (W j)]
  (π : ∀ i, Representation K (GeneralLinear (μ.blocksFun i) F) (V i))
  (τ : ∀ j, Representation K (GeneralLinear (ν.blocksFun j) F) (W j))
  (A : ParameterMatrix μ ν)
  (χ : ∀ i j, IrreducibleCharacter K (GeneralLinear (A i j) F))

theorem finrank_parabolic_intertwining_pos_of_table
    (hrow : ∀ i, 0 < Module.finrank K ((π i).IntertwiningMap
      ((A.rowDecomposition i).induction
        (externalTensorFamily (fun j => (χ i j).representation)))))
    (hcolumn : ∀ j, 0 < Module.finrank K ((τ j).IntertwiningMap
      ((A.columnDecomposition j).induction
        (externalTensorFamily (fun i => (χ i j).representation))))) :
    0 < Module.finrank K ((parabolicProduct μ π).IntertwiningMap (parabolicProduct ν τ)) := by
  classical
  rw [parabolic_tabular_multiplicity]
  apply Finset.sum_pos_iff.mpr
  refine ⟨A, Finset.mem_univ A, Finset.sum_pos_iff.mpr ?_⟩
  refine ⟨χ, Finset.mem_univ χ, Nat.mul_pos ?_ ?_⟩
  · exact Finset.prod_pos (fun i _ => hrow i)
  · exact Finset.prod_pos (fun j _ => hcolumn j)

theorem exists_common_parabolic_constituent_of_table
    (hrow : ∀ i, 0 < Module.finrank K ((π i).IntertwiningMap
      ((A.rowDecomposition i).induction
        (externalTensorFamily (fun j => (χ i j).representation)))))
    (hcolumn : ∀ j, 0 < Module.finrank K ((τ j).IntertwiningMap
      ((A.columnDecomposition j).induction
        (externalTensorFamily (fun i => (χ i j).representation))))) :
    ∃ η : IrreducibleCharacter K (GeneralLinear n F),
      IsSubrepresentation η.representation (parabolicProduct μ π) ∧
        IsSubrepresentation η.representation (parabolicProduct ν τ) :=
  exists_common_constituent_of_finrank_intertwining_pos _ _
    (finrank_parabolic_intertwining_pos_of_table μ ν π τ A χ hrow hcolumn)

end FiniteGeneralLinear
