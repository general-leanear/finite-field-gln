module

public import FiniteGeneralLinear.ParabolicInduction.Mackey.CuspidalCells
public import FiniteGeneralLinear.ParabolicInduction.Products.NormalizedInduction
public import FiniteGeneralLinear.FiniteGroup.Mackey.CoinductionMackeyFixed

/-!
# The column kernel on an unsplit row table

If every row of a Bruhat table has one nonempty cell, the column Levi
kernel acts trivially on every row block. Indeed its common cell projection
is trivial, and the projection of a row with one nonempty block is injective.
Conjugating by the row-parabolic part of an arbitrary Bruhat representative
gives the same assertion for its actual parabolic-unipotent intersection.

This is the geometric step after cuspidality has excluded split rows. It
does not require a hypothesis on representations or coefficient fields.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F : Type*} [Field F] {n : ℕ} {μ ν : Composition n}

/-- If each row has one nonempty cell, its cell Levi is the whole row Levi.
There is no matching condition on the columns. -/
def ParameterMatrix.rowGroupEquivOfUnsplit
    (A : ParameterMatrix μ ν) (hA : ∀ i, ∃! j, 0 < A i j) :
    (∀ i j, GeneralLinear (A i j) F) ≃* LeviGroup (F := F) μ :=
  MulEquiv.piCongrRight (fun i => (A.rowDecomposition i).embeddingEquiv
    (le_of_eq ((A.rowDecomposition i).active_card_eq_one_iff.mpr (hA i))))

/-- The row action of the diagonal-cell section is the unsplit row-group
identification. -/
theorem ParameterMatrix.rowLevi_cellSection_of_unsplit
    (A : ParameterMatrix μ ν) (hA : ∀ i, ∃! j, 0 < A i j)
    (d : ∀ i j, GeneralLinear (A i j) F) :
    A.rowLevi (A.cellSection d) = A.rowGroupEquivOfUnsplit hA d := by
  funext i
  exact congrArg Subtype.val (congrFun (A.rowQuotient_cellSection d) i)

/-- The diagonal-cell section realizes the whole row Levi on an unsplit
table. Recording it as a homomorphism permits restriction of representations
to a selected original row. -/
def ParameterMatrix.rowSectionOfUnsplit
    (A : ParameterMatrix μ ν) (hA : ∀ i, ∃! j, 0 < A i j) :
    LeviGroup (F := F) μ →* A.intersection (F := F) :=
  A.cellSection.comp (A.rowGroupEquivOfUnsplit hA).symm.toMonoidHom

/-- The unsplit row section retains the prescribed original row action. -/
theorem ParameterMatrix.rowLevi_rowSectionOfUnsplit
    (A : ParameterMatrix μ ν) (hA : ∀ i, ∃! j, 0 < A i j)
    (r : LeviGroup (F := F) μ) :
    A.rowLevi (A.rowSectionOfUnsplit hA r) = r := by
  change A.rowLevi (A.cellSection ((A.rowGroupEquivOfUnsplit hA).symm r)) = r
  rw [A.rowLevi_cellSection_of_unsplit hA, MulEquiv.apply_symm_apply]

/-- The unsplit row section fixes a column whenever it fixes all original
rows contributing to that column. -/
theorem ParameterMatrix.rowSectionOfUnsplit_columnLevi_eq_one
    (A : ParameterMatrix μ ν) (hA : ∀ i, ∃! j, 0 < A i j)
    (r : LeviGroup (F := F) μ) (j : Fin ν.length)
    (hr : ∀ i, 0 < A i j → r i = 1) :
    A.columnLevi (A.rowSectionOfUnsplit hA r) j = 1 := by
  let e := A.rowGroupEquivOfUnsplit (F := F) hA
  let d := e.symm r
  have hdcol : A.cellSwap d j = 1 := by
    funext i
    by_cases hij : 0 < A i j
    · change ((A.rowDecomposition i).embeddingEquiv
        (le_of_eq ((A.rowDecomposition i).active_card_eq_one_iff.mpr (hA i)))).symm (r i) j = 1
      rw [hr i hij, map_one]
      rfl
    · have hz : A i j = 0 := Nat.eq_zero_of_not_pos hij
      have : Subsingleton (GeneralLinear (A i j) F) := by rw [hz]; infer_instance
      exact Subsingleton.elim _ _
  have he := congrFun (A.columnQuotient_cellSection d) j
  have hq : A.columnQuotient (A.cellSection d) j = 1 := by
    rw [he]
    change (A.columnDecomposition j).sectionHom (A.cellSwap d j) = 1
    rw [hdcol]
    exact map_one (A.columnDecomposition j).sectionHom
  exact congrArg Subtype.val hq

/-- Every row action lifts to the intersection, with identity action on
each column whose rows are fixed. The diagonal-cell section gives a single
lift satisfying all these column conditions simultaneously. -/
theorem ParameterMatrix.exists_rowLevi_lift_of_unsplit
    (A : ParameterMatrix μ ν) (hA : ∀ i, ∃! j, 0 < A i j)
    (r : LeviGroup (F := F) μ) :
    ∃ g : A.intersection (F := F), A.rowLevi g = r ∧
      ∀ j, (∀ i, 0 < A i j → r i = 1) → A.columnLevi g j = 1 :=
  ⟨A.rowSectionOfUnsplit hA r, A.rowLevi_rowSectionOfUnsplit hA r,
    A.rowSectionOfUnsplit_columnLevi_eq_one hA r⟩

/-- A row contained in one column is fixed whenever that column's graded
action is trivial. No condition on the other rows or columns is needed. -/
theorem ParameterMatrix.rowLevi_apply_eq_one_of_unsplit
    (A : ParameterMatrix μ ν) (i : Fin μ.length) (j : Fin ν.length)
    (hij : 0 < A i j) (hrow : ∀ l, 0 < A i l → l = j)
    (g : A.intersection (F := F)) (hg : A.columnLevi g j = 1) :
    A.rowLevi g i = 1 := by
  have hcol : A.columnQuotient g j = 1 := Subtype.ext hg
  have hcell : A.cellProjection g i j = 1 := by
    have he := congrArg (fun d => d i j) (A.columnQuotient_projection g)
    change (A.columnDecomposition j).projection (A.columnQuotient g j) i = _ at he
    rw [hcol, map_one] at he
    exact he.symm
  have hcells : A.cellProjection g i = 1 := by
    funext l
    by_cases hl : l = j
    · subst l
      exact hcell
    · have hz : A i l = 0 := Nat.eq_zero_of_not_pos (fun h => hl (hrow l h))
      have : Subsingleton (GeneralLinear (A i l) F) := by rw [hz]; infer_instance
      exact Subsingleton.elim _ _
  have hrowone : A.rowQuotient g i = 1 := by
    apply (A.rowDecomposition i).projection_injective
      (le_of_eq ((A.rowDecomposition i).active_card_eq_one_iff.mpr ⟨j, hij, hrow⟩))
    rw [map_one]
    exact (congrFun (A.rowQuotient_projection g) i).trans hcells
  exact congrArg Subtype.val hrowone

/-- For an unsplit row table, triviality of the column Levi action forces
triviality of the row Levi action. Empty cells are allowed. -/
theorem ParameterMatrix.rowLevi_eq_one_of_unsplit
    (A : ParameterMatrix μ ν) (hA : ∀ i, ∃! j, 0 < A i j)
    (g : A.intersection (F := F)) (hg : A.columnLevi g = 1) :
    A.rowLevi g = 1 := by
  funext i
  obtain ⟨j, hij, hj⟩ := hA i
  exact A.rowLevi_apply_eq_one_of_unsplit i j hij hj g (congrFun hg j)

/-- For any representative in an unsplit Bruhat double coset, the
trivial action on one column fixes every row lying entirely in that
column. Conjugation by the two parabolics preserves this condition. -/
theorem leviProjection_apply_eq_one_of_unsplit_bruhat
    (A : ParameterMatrix μ ν) (i : Fin μ.length) (j : Fin ν.length)
    (hij : 0 < A i j) (hrow : ∀ l, 0 < A i l → l = j)
    (g : GeneralLinear n F)
    (hg : g ∈ DoubleCoset.doubleCoset A.representative
      (parabolic (F := F) μ) (parabolic (F := F) ν))
    (u : parabolic (F := F) μ) (v : parabolic (F := F) ν)
    (huv : g⁻¹ * u.val * g = v.val) (hv : leviProjection ν v j = 1) :
    leviProjection μ u i = 1 := by
  obtain ⟨p, hp, q, hq, he⟩ := DoubleCoset.mem_doubleCoset.mp hg
  let p' : parabolic (F := F) μ := ⟨p, hp⟩
  let q' : parabolic (F := F) ν := ⟨q, hq⟩
  let a := p'⁻¹ * u * p'
  let b := q' * v * q'⁻¹
  have hab : A.representative⁻¹ * a.val * A.representative = b.val := by
    change A.representative⁻¹ * (p⁻¹ * u.val * p) * A.representative =
      q * v.val * q⁻¹
    rw [← huv]
    simp only [he]
    group
  have ha : a.val ∈ A.intersection := by
    refine ⟨a.property, ?_⟩
    change A.representative⁻¹ * a.val * A.representative ∈ parabolic ν
    rw [hab]
    exact b.property
  let t : A.intersection (F := F) := ⟨a.val, ha⟩
  have hcol : A.columnInclusion t = b := Subtype.ext hab
  have ht : A.columnLevi t j = 1 := by
    change leviProjection ν (A.columnInclusion t) j = 1
    rw [hcol]
    change leviProjection ν (q' * v * q'⁻¹) j = 1
    simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, hv,
      mul_one, mul_inv_cancel]
  have haone : leviProjection μ a i = 1 :=
    A.rowLevi_apply_eq_one_of_unsplit i j hij hrow t ht
  have hua : u = p' * a * p'⁻¹ := by dsimp [a]; group
  rw [hua]
  simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, haone,
    mul_one, mul_inv_cancel]

/-- For any representative in an unsplit Bruhat double coset, the
intersection with the conjugate column radical lies in the row radical. -/
theorem leviProjection_eq_one_of_unsplit_bruhat
    (A : ParameterMatrix μ ν) (hA : ∀ i, ∃! j, 0 < A i j)
    (g : GeneralLinear n F)
    (hg : g ∈ DoubleCoset.doubleCoset A.representative
      (parabolic (F := F) μ) (parabolic (F := F) ν))
    (u : coindMackeyIntersection (parabolic (F := F) μ).subtype
      (unipotentRadical ν) g) : leviProjection μ u.val = 1 := by
  obtain ⟨v, hv, hvu⟩ := u.property
  change v.val = g⁻¹ * u.val.val * g at hvu
  funext i
  obtain ⟨j, hij, hj⟩ := hA i
  exact leviProjection_apply_eq_one_of_unsplit_bruhat A i j hij hj g hg
    u.val v hvu.symm (congrFun hv j)

/-- The same kernel assertion in arbitrary ordered block coordinates,
using the canonical normalization of the original parabolic. -/
theorem BlockDecomposition.projection_label_eq_one_of_unsplit_bruhat
    (D : BlockDecomposition n) (A : ParameterMatrix D.normalization.composition ν)
    (i : Fin D.normalization.composition.length) (j : Fin ν.length)
    (hij : 0 < A i j) (hrow : ∀ l, 0 < A i l → l = j) (g : GeneralLinear n F)
    (hg : (permutationMatrix (F := F) D.normalization.permutation)⁻¹ * g ∈
      DoubleCoset.doubleCoset A.representative
        (FiniteGeneralLinear.parabolic (F := F) D.normalization.composition)
        (FiniteGeneralLinear.parabolic (F := F) ν))
    (u : D.parabolic (F := F)) (v : FiniteGeneralLinear.parabolic (F := F) ν)
    (huv : g⁻¹ * u.val * g = v.val) (hv : leviProjection ν v j = 1) :
    D.projection u (D.normalization.label i) = 1 := by
  let N := D.normalization
  let w := permutationMatrix (F := F) N.permutation
  let a := N.parabolicEquiv.symm u
  have hav : (w⁻¹ * g)⁻¹ * a.val * (w⁻¹ * g) = v.val := by
    change (w⁻¹ * g)⁻¹ * (w⁻¹ * u.val * w) * (w⁻¹ * g) = v.val
    calc
      _ = g⁻¹ * u.val * g := by group
      _ = v.val := huv
  have hn := leviProjection_apply_eq_one_of_unsplit_bruhat A i j hij hrow
    (w⁻¹ * g) hg a v hav hv
  have he := congrFun (N.projection_parabolicEquiv a) (N.label i)
  rw [N.leviEquiv_apply, hn, map_one] at he
  simpa only [a, MulEquiv.apply_symm_apply] using he

/-- The whole column kernel is trivial on all original blocks once every
row is unsplit; the normalization retains their original ordering. -/
theorem BlockDecomposition.projection_eq_one_of_unsplit_bruhat
    (D : BlockDecomposition n) (A : ParameterMatrix D.normalization.composition ν)
    (hA : ∀ i, ∃! j, 0 < A i j) (g : GeneralLinear n F)
    (hg : (permutationMatrix (F := F) D.normalization.permutation)⁻¹ * g ∈
      DoubleCoset.doubleCoset A.representative
        (FiniteGeneralLinear.parabolic (F := F) D.normalization.composition)
        (FiniteGeneralLinear.parabolic (F := F) ν))
    (u : coindMackeyIntersection D.parabolic.subtype (unipotentRadical ν) g) :
    D.projection u.val = 1 := by
  let N := D.normalization
  let w := permutationMatrix (F := F) N.permutation
  let a := N.parabolicEquiv.symm u.val
  have ha : a ∈ coindMackeyIntersection
      (FiniteGeneralLinear.parabolic (F := F) N.composition).subtype
      (unipotentRadical ν) (w⁻¹ * g) := by
    change (w⁻¹ * g)⁻¹ * (w⁻¹ * u.val.val * w) * (w⁻¹ * g) ∈ unipotentRadical ν
    have he : (w⁻¹ * g)⁻¹ * (w⁻¹ * u.val.val * w) * (w⁻¹ * g) =
        g⁻¹ * u.val.val * g := by group
    rw [he]
    exact u.property
  have hnorm := leviProjection_eq_one_of_unsplit_bruhat A hA (w⁻¹ * g) hg ⟨a, ha⟩
  have h := (N.projection_eq_one_iff a).mpr hnorm
  simpa only [a, MulEquiv.apply_symm_apply] using h

end FiniteGeneralLinear
