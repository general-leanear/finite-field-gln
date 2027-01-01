module

public import FiniteGeneralLinear.ParabolicInduction.Mackey.MatchingJacquet

/-!
# Inner products of products of cuspidal representations

Theorem 3.18: the intertwining dimension is the number of bijections matching
isomorphic cuspidal factors. Degree equality is part of the matching, so the
statement covers different compositions and includes the unequal-length case.

## References

- Carmon2023, §5.1, branching tables (5.1)–(5.2), and Lemmas 5.2–5.4
(cuspidal Speh and Steinberg
  induction).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F k : Type*} [Field F] [Finite F] [Field k] [CharZero k] [IsAlgClosed k]
  {n : ℕ} {μ ν : Composition n}
  {V : Fin μ.length → Type*} {W : Fin ν.length → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, Module.Finite k (V i)]
  [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)] [∀ j, Module.Finite k (W j)]

namespace ParameterMatrix

/-- Nonmatching Mackey-Jacquet summands vanish for cuspidal inducing data. -/
theorem finrank_cuspidal_nonmatching_eq_zero (A : ParameterMatrix μ ν)
    (π : ∀ i, Representation k (GeneralLinear (μ.blocksFun i) F) (V i))
    (τ : ∀ j, Representation k (GeneralLinear (ν.blocksFun j) F) (W j))
    (hπ : ∀ i, IsCuspidal (π i)) (hτ : ∀ j, IsCuspidal (τ j)) (hA : ¬ A.IsMatching) :
    Module.finrank k (Representation.IntertwiningMap
      (A.columnCellJacquet (externalTensorFamily τ))
      (A.rowCellJacquet (externalTensorFamily π))) = 0 := by
  classical
  rw [finrank_intertwining_eq_sum_multiplicities,
    ← Equiv.sum_comp IrreducibleCharacter.tensorMatrixEquiv
      (fun χ => multiplicity χ (A.columnCellJacquet (externalTensorFamily τ)) *
        multiplicity χ (A.rowCellJacquet (externalTensorFamily π)))]
  apply Finset.sum_eq_zero
  intro χ _
  rw [A.column_cell_multiplicity, A.row_cell_multiplicity, Nat.mul_comm]
  exact A.cuspidal_tabular_summand_eq_zero π τ hπ hτ hA χ

end ParameterMatrix

/-- A cuspidal product's inner product is a sum over the matching matrices only. -/
theorem finrank_cuspidal_products_eq_sum_matching
    (π : ∀ i, Representation k (GeneralLinear (μ.blocksFun i) F) (V i))
    (τ : ∀ j, Representation k (GeneralLinear (ν.blocksFun j) F) (W j))
    (hπ : ∀ i, IsCuspidal (π i)) (hτ : ∀ j, IsCuspidal (τ j)) :
    Module.finrank k ((parabolicProduct μ π).IntertwiningMap (parabolicProduct ν τ)) =
      ∑ A : {A : ParameterMatrix μ ν // A.IsMatching},
        ∏ i, Module.finrank k ((π i).IntertwiningMap (A.property.matchedFactors τ i)) := by
  classical
  rw [finrank_intertwining_comm]
  unfold parabolicProduct
  rw [finrank_parabolic_intertwining_jacquet]
  let f := fun A : ParameterMatrix μ ν => Module.finrank k (Representation.IntertwiningMap
    (A.columnCellJacquet (externalTensorFamily τ)) (A.rowCellJacquet (externalTensorFamily π)))
  change ∑ A, f A = _
  calc
    ∑ A, f A = ∑ A ∈ Finset.univ.filter (fun A => A.IsMatching), f A := by
      symm
      apply Finset.sum_filter_of_ne
      intro A _ h
      by_contra hA
      exact h (A.finrank_cuspidal_nonmatching_eq_zero π τ hπ hτ hA)
    _ = ∑ A : {A : ParameterMatrix μ ν // A.IsMatching}, f A.val :=
      Finset.sum_subtype _ (by simp) _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro A _
      exact A.property.finrank_matching_jacquet π τ

/-- A bijection matching both the degrees and the isomorphism classes of the factors. -/
def CuspidalMatching
    (π : ∀ i, Representation k (GeneralLinear (μ.blocksFun i) F) (V i))
    (τ : ∀ j, Representation k (GeneralLinear (ν.blocksFun j) F) (W j)) :=
  {e : ParameterMatrix.DegreeMatching μ ν // ∀ i,
    Nonempty ((π i).Equiv
      ((τ (e.val i)).comp (generalLinearCongr (e.property i)).toMonoidHom))}

/-- Theorem 3.18: the number of matching permutations is the intertwining dimension. -/
theorem finrank_cuspidal_products
    (π : ∀ i, Representation k (GeneralLinear (μ.blocksFun i) F) (V i))
    (τ : ∀ j, Representation k (GeneralLinear (ν.blocksFun j) F) (W j))
    [∀ i, Representation.IsIrreducible (π i)] [∀ j, Representation.IsIrreducible (τ j)]
    (hπ : ∀ i, IsCuspidal (π i)) (hτ : ∀ j, IsCuspidal (τ j)) :
    Module.finrank k ((parabolicProduct μ π).IntertwiningMap (parabolicProduct ν τ)) =
      Nat.card (CuspidalMatching π τ) := by
  classical
  let := Fintype.ofFinite (ParameterMatrix.DegreeMatching μ ν)
  let : Finite (CuspidalMatching π τ) := by unfold CuspidalMatching; infer_instance
  let := Fintype.ofFinite (CuspidalMatching π τ)
  let p := fun e : ParameterMatrix.DegreeMatching μ ν => ∀ i,
    Nonempty ((π i).Equiv
      ((τ (e.val i)).comp (generalLinearCongr (e.property i)).toMonoidHom))
  rw [finrank_cuspidal_products_eq_sum_matching π τ hπ hτ]
  have heq (A : {A : ParameterMatrix μ ν // A.IsMatching}) :
      (∏ i, Module.finrank k ((π i).IntertwiningMap (A.property.matchedFactors τ i))) =
        if p (ParameterMatrix.matchingEquiv A) then 1 else 0 := by
    have hi (i) : Representation.IsIrreducible (A.property.matchedFactors τ i) :=
      (irreducible_comp_groupEquiv_iff (generalLinearCongr (A.property.degree_eq i))
        (τ (A.property.equiv i))).mp inferInstance
    simp only [finrank_intertwining_irreducible, Fintype.prod_boole]
    congr 1
  simp_rw [heq]
  rw [Equiv.sum_comp ParameterMatrix.matchingEquiv (fun e => if p e then 1 else 0)]
  change (∑ e, if p e then 1 else 0) = Nat.card {e // p e}
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole, Nat.cast_id]

end FiniteGeneralLinear
