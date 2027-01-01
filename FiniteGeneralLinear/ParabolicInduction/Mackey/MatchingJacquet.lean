module

public import FiniteGeneralLinear.ParabolicInduction.Mackey.MatchingCellGroups

/-!
# Mackey summands for matching matrices

A matching matrix contributes the product of the intertwining dimensions of its
paired factors. The block identifications are the canonical degree transports.

## References

- Carmon2023, Theorems 3.15 and 3.18 (tabular multiplicity and
cuspidal intertwiners);
  Math738Lectures, Chapter 4, sections on parabolic induction and cuspidal representations.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.ParameterMatrix.IsMatching

variable {n : ℕ} {μ ν : Composition n} {A : ParameterMatrix μ ν} (hA : A.IsMatching)
  {F k : Type*} [Field F] [Finite F] [Field k] [CharZero k]
  {V : Fin μ.length → Type*} {W : Fin ν.length → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, Module.Finite k (V i)]
  [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)] [∀ j, Module.Finite k (W j)]

/-- For a matching, the row Jacquet character is the original row character. -/
theorem row_jacquet_character (hA : A.IsMatching)
    (π : ∀ i, Representation k (GeneralLinear (μ.blocksFun i) F) (V i))
    (d : ∀ i j, GeneralLinear (A i j) F) :
    Representation.character (A.rowCellJacquet (externalTensorFamily π)) d =
      ∏ i, (π i).character ((A.rowDecomposition i).embedding (d i)) := by
  rw [Representation.char_iso (A.rowJacquetTensorEquiv π), externalTensorFamily_character]
  apply Finset.prod_congr rfl
  intro i _
  exact congrFun (Representation.char_iso
    ((A.rowDecomposition i).jacquetSingleBlockEquiv (hA.row_active_card i).le (π i))) (d i)

/-- For a matching, the column Jacquet character is the original column character. -/
theorem column_jacquet_character (hA : A.IsMatching)
    (τ : ∀ j, Representation k (GeneralLinear (ν.blocksFun j) F) (W j))
    (d : ∀ i j, GeneralLinear (A i j) F) :
    Representation.character (A.columnCellJacquet (externalTensorFamily τ)) d =
      ∏ j, (τ j).character ((A.columnDecomposition j).embedding (fun i => d i j)) := by
  rw [Representation.char_iso (A.columnJacquetTensorEquiv τ)]
  change (externalTensorFamily (fun j => (A.columnDecomposition j).jacquet (τ j))).character
    (A.cellSwap d) = _
  erw [externalTensorFamily_character]
  apply Finset.prod_congr rfl
  intro j _
  exact congrFun (Representation.char_iso
    ((A.columnDecomposition j).jacquetSingleBlockEquiv (hA.column_active_card j).le (τ j)))
      (fun i => d i j)

/-- The paired column factors, viewed as representations of the row block groups. -/
def matchedFactors
    (τ : ∀ j, Representation k (GeneralLinear (ν.blocksFun j) F) (W j))
    (i : Fin μ.length) : Representation k (GeneralLinear (μ.blocksFun i) F) (W (hA.equiv i)) :=
  (τ (hA.equiv i)).comp (generalLinearCongr (hA.degree_eq i)).toMonoidHom

/-- The exact contribution of a matching double coset, for arbitrary finite-dimensional factors. -/
theorem finrank_matching_jacquet [IsAlgClosed k]
    (π : ∀ i, Representation k (GeneralLinear (μ.blocksFun i) F) (V i))
    (τ : ∀ j, Representation k (GeneralLinear (ν.blocksFun j) F) (W j)) :
    Module.finrank k (Representation.IntertwiningMap
      (A.columnCellJacquet (externalTensorFamily τ))
      (A.rowCellJacquet (externalTensorFamily π))) =
      ∏ i, Module.finrank k ((π i).IntertwiningMap (hA.matchedFactors τ i)) := by
  let ρ := (externalTensorFamily π).comp hA.rowGroupEquiv.toMonoidHom
  let σ := (externalTensorFamily (hA.matchedFactors τ)).comp hA.rowGroupEquiv.toMonoidHom
  have hrow : Representation.character (A.rowCellJacquet (externalTensorFamily π)) =
      Representation.character ρ := by
    funext d
    rw [hA.row_jacquet_character]
    change _ = (externalTensorFamily π).character (hA.rowGroupEquiv d)
    rw [externalTensorFamily_character]
    rfl
  have hcol : Representation.character (A.columnCellJacquet (externalTensorFamily τ)) =
      Representation.character σ := by
    funext d
    rw [hA.column_jacquet_character]
    change _ = (externalTensorFamily (hA.matchedFactors τ)).character (hA.rowGroupEquiv d)
    rw [externalTensorFamily_character, ← Equiv.prod_comp hA.equiv
      (fun j => (τ j).character ((A.columnDecomposition j).embedding (fun i => d i j)))]
    apply Finset.prod_congr rfl
    intro i _
    rw [hA.column_embedding_eq_row]
    rfl
  rw [finrank_intertwining_character_congr_left _ _ _ hcol,
    finrank_intertwining_character_congr_right _ _ _ hrow]
  rw [← (intertwiningGroupEquiv hA.rowGroupEquiv
    (externalTensorFamily (hA.matchedFactors τ)) (externalTensorFamily π)).finrank_eq]
  rw [finrank_externalTensorFamily_intertwining]
  apply Finset.prod_congr rfl
  intro i _
  exact finrank_intertwining_comm _ _

end FiniteGeneralLinear.ParameterMatrix.IsMatching
