module

public import FiniteGeneralLinear.ParabolicInduction.Support.BlockSupportProduct
public import FiniteGeneralLinear.ParabolicInduction.Bruhat.DiagonalParameterMatrix

/-!
# Irreducibility for disjoint cuspidal supports

The sufficient direction of Corollary 3.25, for any finite family of irreducible
factors. Support additivity forces every contributing cell off the diagonal to
have degree zero. Thus the endomorphism space consists of the identity-coset term.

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
  {n : ℕ} {μ : Composition n} {V : Fin μ.length → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, Module.Finite k (V i)]
  (π : ∀ i, Representation k (GeneralLinear (μ.blocksFun i) F) (V i))
  [∀ i, Representation.IsIrreducible (π i)]

namespace ParameterMatrix

/-- A table with all row and column occurrences can have no positive off-diagonal
cell when the row supports are pairwise disjoint.
-/
theorem eq_diagonal_of_disjoint_supports (A : ParameterMatrix μ μ)
    (hdis : Pairwise (fun i j => Disjoint (cuspidalSupport (π i)) (cuspidalSupport (π j))))
    (χ : ∀ i j, IrreducibleCharacter k (GeneralLinear (A i j) F))
    (hrow : ∀ i, Module.finrank k ((π i).IntertwiningMap
      ((A.rowDecomposition i).induction
        (externalTensorFamily (fun j => (χ i j).representation)))) ≠ 0)
    (hcol : ∀ j, Module.finrank k ((π j).IntertwiningMap
      ((A.columnDecomposition j).induction
        (externalTensorFamily (fun i => (χ i j).representation)))) ≠ 0) :
    A = diagonal μ := by
  apply A.eq_diagonal_of_offDiagonal_eq_zero
  intro i j hij
  by_contra hdeg
  have hχ : cuspidalSupport (χ i j).representation ≠ 0 := by
    intro h
    exact hdeg ((cuspidalSupport_eq_zero_iff _).mp h)
  obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hχ
  have hr := (A.rowDecomposition i).cuspidalSupport_of_induction_multiplicity_ne_zero
    (k := k) (V := fun j => Fin (χ i j).dimension → k)
    (fun j => (χ i j).representation) (π i) (hrow i)
  let θ : ∀ i : Fin (A.columnDecomposition j).length,
      Representation k (GeneralLinear ((A.columnDecomposition j).size i) F)
        (Fin (χ i j).dimension → k) := fun i => (χ i j).representation
  let : ∀ i, Representation.IsIrreducible (θ i) := fun i =>
    inferInstanceAs (Representation.IsIrreducible (χ i j).representation)
  have hs := (A.columnDecomposition j).cuspidalSupport_of_induction_multiplicity_ne_zero
    (k := k) (V := fun i => Fin (χ i j).dimension → k)
    θ (π j) (hcol j)
  have hci : c ∈ cuspidalSupport (π i) := by
    rw [hr]
    exact Multiset.mem_of_le
      (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j)) hc
  have hcj : c ∈ cuspidalSupport (π j) := by
    rw [hs]
    exact Multiset.mem_of_le
      (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)) hc
  exact (Multiset.disjoint_left.mp (hdis hij)) hci hcj

/-- For pairwise disjoint supports, only the diagonal Mackey term survives. -/
theorem finrank_cell_eq_zero_of_ne_diagonal (A : ParameterMatrix μ μ)
    (hdis : Pairwise (fun i j => Disjoint (cuspidalSupport (π i)) (cuspidalSupport (π j))))
    (hA : A ≠ diagonal μ) :
    Module.finrank k (Representation.IntertwiningMap
      (A.columnCellJacquet (externalTensorFamily π))
      (A.rowCellJacquet (externalTensorFamily π))) = 0 := by
  classical
  rw [finrank_intertwining_eq_sum_multiplicities,
    ← Equiv.sum_comp IrreducibleCharacter.tensorMatrixEquiv
      (fun χ => multiplicity χ (A.columnCellJacquet (externalTensorFamily π)) *
        multiplicity χ (A.rowCellJacquet (externalTensorFamily π)))]
  apply Finset.sum_eq_zero
  intro χ _
  rw [A.column_cell_multiplicity, A.row_cell_multiplicity]
  by_contra h
  have hcol := (Finset.prod_ne_zero_iff).mp (mul_ne_zero_iff.mp h).1
  have hrow := (Finset.prod_ne_zero_iff).mp (mul_ne_zero_iff.mp h).2
  exact hA (A.eq_diagonal_of_disjoint_supports π hdis χ
    (fun i => hrow i (Finset.mem_univ i)) (fun j => hcol j (Finset.mem_univ j)))

/-- The identity-coset endomorphism contribution is one for irreducible block factors. -/
theorem finrank_diagonal_cell :
    Module.finrank k (Representation.IntertwiningMap
      ((diagonal μ).columnCellJacquet (externalTensorFamily π))
      ((diagonal μ).rowCellJacquet (externalTensorFamily π))) = 1 := by
  rw [(diagonal_isMatching μ).finrank_matching_jacquet]
  apply Finset.prod_eq_one
  intro i _
  have he : (diagonal_isMatching μ).equiv i = i := by rw [diagonal_equiv]; rfl
  have hchar : Representation.character ((diagonal_isMatching μ).matchedFactors π i) =
      Representation.character (π i) := by
    have hc (j) (hd : μ.blocksFun i = μ.blocksFun j) (hj : j = i) :
        Representation.character ((π j).comp (generalLinearCongr hd).toMonoidHom) =
          Representation.character (π i) := by
      subst j
      rfl
    unfold IsMatching.matchedFactors
    exact hc _ _ he
  rw [finrank_intertwining_character_congr_right _ _ _ hchar]
  exact Representation.IsIrreducible.finrank_intertwiningMap_self (π i)

end ParameterMatrix

/-- A product of irreducibles with pairwise disjoint cuspidal supports is irreducible. -/
theorem parabolicProduct_irreducible_of_disjoint_supports
    (hdis : Pairwise (fun i j => Disjoint (cuspidalSupport (π i)) (cuspidalSupport (π j)))) :
    Representation.IsIrreducible (parabolicProduct μ π) := by
  classical
  apply irreducible_of_finrank_end_eq_one
  unfold parabolicProduct
  rw [finrank_parabolic_intertwining_jacquet, Finset.sum_eq_single (ParameterMatrix.diagonal μ)]
  · exact ParameterMatrix.finrank_diagonal_cell π
  · intro A _ hA
    exact A.finrank_cell_eq_zero_of_ne_diagonal π hdis hA
  · simp

end FiniteGeneralLinear
