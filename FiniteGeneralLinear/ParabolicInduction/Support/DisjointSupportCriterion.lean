module

public import FiniteGeneralLinear.ParabolicInduction.Support.SupportCoupling
public import FiniteGeneralLinear.ParabolicInduction.Mackey.SymmetricTables

/-!
# The disjoint-support irreducibility criterion

Corollary 3.25, generalized to every finite family. If two supports meet, move
one shared cuspidal class into the two off-diagonal cells of a symmetric table.
The resulting nonidentity Mackey term is positive, in addition to the identity
term. Hence the induced representation cannot be irreducible.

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

/-- The sum of the degrees, as an additive function of a multiset. -/
def cuspidalDegreeSum : Multiset (GeneralLinearIrreducible F k) →+ ℕ where
  toFun S := (S.map Sigma.fst).sum
  map_zero' := by simp
  map_add' _ _ := by simp

/-- Irreducibility forces the inducing supports to be pairwise disjoint. -/
theorem disjoint_supports_of_parabolicProduct_irreducible
    [Representation.IsIrreducible (parabolicProduct μ π)] :
    Pairwise (fun i j => Disjoint (cuspidalSupport (π i)) (cuspidalSupport (π j))) := by
  classical
  intro a b hab
  apply Multiset.disjoint_left.mpr
  intro c ha hb
  let S := fun i => cuspidalSupport (π i)
  let T := supportCoupling S a b c
  have hT (i) : ∑ j, T i j = S i := supportCoupling_row_sum S hab c ha hb i
  let deg := cuspidalDegreeSum (F := F) (k := k)
  have hdeg (i) : ∑ j, deg (T i j) = μ.blocksFun i := by
    rw [← map_sum, hT]
    exact cuspidalSupport_degree_sum (π i)
  let A : ParameterMatrix μ μ :=
    { entries i j := deg (T i j)
      row_sum := hdeg
      col_sum j := by
        calc
          ∑ i, deg (T i j) = ∑ i, deg (T j i) := by
            apply Finset.sum_congr rfl
            intro i _
            exact congrArg deg (supportCoupling_symm S a b c i j)
          _ = μ.blocksFun j := hdeg j }
  have hentry : A a b = c.1 := by
    change deg (supportCoupling S a b c a b) = c.1
    rw [supportCoupling_cross S hab]
    simp [deg, cuspidalDegreeSum]
  have hA : A ≠ ParameterMatrix.diagonal μ := by
    intro he
    have hz := congrArg (fun B : ParameterMatrix μ μ => B a b) he
    rw [hentry, ParameterMatrix.diagonal_apply, ite_eq_right hab] at hz
    exact Nat.ne_of_gt (degree_pos_of_mem_cuspidalSupport (π a) ha) hz
  have hex (i) := exists_inducing_factors_of_support_partition (π i) (A.rowDecomposition i)
    (T i) (hT i) (fun _ => rfl)
  choose χ hrow hs using hex
  have hχ (i j) : (⟨A i j, χ i j⟩ : GeneralLinearIrreducible F k) = ⟨A j i, χ j i⟩ := by
    by_cases hij : i = j
    · subst j; rfl
    have he : cuspidalSupport (χ i j).representation =
        cuspidalSupport (χ j i).representation := by
      rw [hs, hs]
      exact supportCoupling_symm S a b c i j
    have hc : (cuspidalSupport (χ i j).representation).card ≤ 1 := by
      rw [hs]
      exact supportCoupling_offDiagonal_card S a b c hij
    have hclass := class_eq_of_small_support (χ i j).representation (χ j i).representation he hc
    rw [generalLinearIrreducibleClass_representation,
      generalLinearIrreducibleClass_representation] at hclass
    exact hclass
  have hrow' (i) : Module.finrank k ((π i).IntertwiningMap
      ((A.rowDecomposition i).induction
        (externalTensorFamily (fun j => (χ i j).representation)))) ≠ 0 := by
    let := irreducible_nontrivial (π i)
    exact (hrow i).finrank_ne_zero
  have hcol' (j) : Module.finrank k ((π j).IntertwiningMap
      ((A.columnDecomposition j).induction
        (externalTensorFamily (fun i => (χ i j).representation)))) ≠ 0 := by
    rw [A.column_multiplicity_eq_row_of_symmetric_classes π χ hχ]
    exact hrow' j
  have hcell := A.finrank_cell_ne_zero_of_occurrences π χ hrow' hcol'
  let f := fun B : ParameterMatrix μ μ => Module.finrank k (Representation.IntertwiningMap
    (B.columnCellJacquet (externalTensorFamily π)) (B.rowCellJacquet (externalTensorFamily π)))
  have hle : f (ParameterMatrix.diagonal μ) + f A ≤ ∑ B, f B := by
    calc
      f (ParameterMatrix.diagonal μ) + f A = ∑ B ∈ {ParameterMatrix.diagonal μ, A}, f B := by
        simp [Ne.symm hA]
      _ ≤ ∑ B, f B := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hdiag : f (ParameterMatrix.diagonal μ) = 1 := ParameterMatrix.finrank_diagonal_cell π
  have hnorm := Representation.IsIrreducible.finrank_intertwiningMap_self (parabolicProduct μ π)
  unfold parabolicProduct at hnorm
  rw [finrank_parabolic_intertwining_jacquet] at hnorm
  change ∑ B, f B = 1 at hnorm
  change f A ≠ 0 at hcell
  omega

/-- Corollary 3.25: a product of irreducibles is irreducible exactly when its
cuspidal supports are pairwise disjoint.
-/
theorem parabolicProduct_irreducible_iff_disjoint_supports :
    Representation.IsIrreducible (parabolicProduct μ π) ↔
      Pairwise (fun i j => Disjoint (cuspidalSupport (π i)) (cuspidalSupport (π j))) :=
  ⟨fun h => by let := h; exact disjoint_supports_of_parabolicProduct_irreducible π,
    parabolicProduct_irreducible_of_disjoint_supports π⟩

end FiniteGeneralLinear
