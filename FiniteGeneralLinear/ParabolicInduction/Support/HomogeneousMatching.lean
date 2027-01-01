module

public import FiniteGeneralLinear.ParabolicInduction.Products.BlockConstituents

/-!
# Matching homogeneous factors

Only matching parameter matrices contribute between products whose homogeneous
labels are distinct. A nonzero intertwiner therefore matches all factor classes.

## References

- Carmon2023, Theorem 3.18, Proposition 3.22, Definition 3.23 and
Corollaries 3.25–3.27 (cuspidal
  supports and homogeneous factorization); Math738Lectures, Chapter 4, section on cuspidal
  representations.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F k : Type*} [Field F] [Finite F] [Field k] [CharZero k] [IsAlgClosed k]
  {n : ℕ} {μ ν : Composition n} {V : Fin μ.length → Type*} {W : Fin ν.length → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, Module.Finite k (V i)]
  [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)] [∀ j, Module.Finite k (W j)]
  (π : ∀ i, Representation k (GeneralLinear (μ.blocksFun i) F) (V i))
  (τ : ∀ j, Representation k (GeneralLinear (ν.blocksFun j) F) (W j))
  [∀ i, Representation.IsIrreducible (π i)] [∀ j, Representation.IsIrreducible (τ j)]
  (c : Fin μ.length → GeneralLinearIrreducible F k)
  (d : Fin ν.length → GeneralLinearIrreducible F k)
  (hc : Function.Injective c) (hd : Function.Injective d)
  (hπ : ∀ i, IsHomogeneous (c i) (π i)) (hτ : ∀ j, IsHomogeneous (d j) (τ j))

include hc hd hπ hτ

namespace ParameterMatrix

/-- Occurring cells can connect only equal homogeneous labels. -/
theorem isMatching_of_homogeneous_occurrences (A : ParameterMatrix μ ν)
    (χ : ∀ i j, IrreducibleCharacter k (GeneralLinear (A i j) F))
    (hrow : ∀ i, Module.finrank k ((π i).IntertwiningMap
      ((A.rowDecomposition i).induction
        (externalTensorFamily (fun j => (χ i j).representation)))) ≠ 0)
    (hcol : ∀ j, Module.finrank k ((τ j).IntertwiningMap
      ((A.columnDecomposition j).induction
        (externalTensorFamily (fun i => (χ i j).representation)))) ≠ 0) : A.IsMatching := by
  have hcell (i j) (hij : 0 < A i j) : c i = d j := by
    have hne : cuspidalSupport (χ i j).representation ≠ 0 := by
      intro h
      exact Nat.ne_of_gt hij ((cuspidalSupport_eq_zero_iff _).mp h)
    obtain ⟨ξ, hξ⟩ := Multiset.exists_mem_of_ne_zero hne
    have hr := (A.rowDecomposition i).cuspidalSupport_of_induction_multiplicity_ne_zero
      (fun j => (χ i j).representation) (π i) (hrow i)
    let θ : ∀ i : Fin (A.columnDecomposition j).length,
        Representation k (GeneralLinear ((A.columnDecomposition j).size i) F)
          (Fin (χ i j).dimension → k) := fun i => (χ i j).representation
    let : ∀ i, Representation.IsIrreducible (θ i) := fun i =>
      inferInstanceAs (Representation.IsIrreducible (χ i j).representation)
    have hs := (A.columnDecomposition j).cuspidalSupport_of_induction_multiplicity_ne_zero
      (k := k) (V := fun i => Fin (χ i j).dimension → k) θ (τ j) (hcol j)
    have hi : ξ ∈ cuspidalSupport (π i) := by
      rw [hr]
      exact Multiset.mem_of_le
        (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j)) hξ
    have hj : ξ ∈ cuspidalSupport (τ j) := by
      rw [hs]
      exact Multiset.mem_of_le
        (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)) hξ
    exact (hπ i ξ hi).symm.trans (hτ j ξ hj)
  constructor
  · intro i
    have hs : 0 < ∑ j, A i j := by rw [A.row_sum]; exact μ.one_le_blocksFun i
    obtain ⟨j, _, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hs)
    have hj := Nat.pos_of_ne_zero hj'
    exact ⟨j, hj, fun j' hj' => hd ((hcell i j' hj').symm.trans (hcell i j hj))⟩
  · intro j
    have hs : 0 < ∑ i, A i j := by rw [A.col_sum]; exact ν.one_le_blocksFun j
    obtain ⟨i, _, hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hs)
    have hi := Nat.pos_of_ne_zero hi'
    exact ⟨i, hi, fun i' hi' => hc ((hcell i' j hi').trans (hcell i j hi).symm)⟩

/-- A nonzero Mackey term between homogeneous products must be a matching term. -/
theorem isMatching_of_homogeneous_cell_ne_zero (A : ParameterMatrix μ ν)
    (hA : Module.finrank k (Representation.IntertwiningMap
      (A.columnCellJacquet (externalTensorFamily τ))
      (A.rowCellJacquet (externalTensorFamily π))) ≠ 0) : A.IsMatching := by
  classical
  rw [finrank_intertwining_eq_sum_multiplicities,
    ← Equiv.sum_comp IrreducibleCharacter.tensorMatrixEquiv
      (fun χ => multiplicity χ (A.columnCellJacquet (externalTensorFamily τ)) *
        multiplicity χ (A.rowCellJacquet (externalTensorFamily π)))] at hA
  obtain ⟨χ, _, hχ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
  rw [A.column_cell_multiplicity, A.row_cell_multiplicity] at hχ
  apply A.isMatching_of_homogeneous_occurrences π τ c d hc hd hπ hτ χ
  · intro i
    exact Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hχ).2 i (Finset.mem_univ i)
  · intro j
    exact Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hχ).1 j (Finset.mem_univ j)

end ParameterMatrix

/-- Products of distinct homogeneous factors can share a constituent only when
their multisets of homogeneous irreducibles agree.
-/
theorem homogeneous_products_classes_eq_of_intertwining_ne_zero
    (h : Module.finrank k ((parabolicProduct μ π).IntertwiningMap (parabolicProduct ν τ)) ≠ 0) :
    inducingClasses π = inducingClasses τ := by
  classical
  rw [finrank_intertwining_comm] at h
  unfold parabolicProduct at h
  rw [finrank_parabolic_intertwining_jacquet] at h
  obtain ⟨A, _, hA⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hm := A.isMatching_of_homogeneous_cell_ne_zero π τ c d hc hd hπ hτ hA
  rw [hm.finrank_matching_jacquet π τ] at hA
  apply LabelMatching.multiset_eq
  refine ⟨hm.equiv, fun i => ?_⟩
  apply (generalLinearIrreducibleClass_eq_iff _ _).mpr
  refine ⟨hm.degree_eq i, ?_⟩
  have hi : Representation.IsIrreducible (hm.matchedFactors τ i) :=
    (irreducible_comp_groupEquiv_iff (generalLinearCongr (hm.degree_eq i))
      (τ (hm.equiv i))).mp inferInstance
  exact (isSubrepresentation_of_finrank_ne_zero
    (Finset.prod_ne_zero_iff.mp hA i (Finset.mem_univ i))).nonempty_equiv

end FiniteGeneralLinear
