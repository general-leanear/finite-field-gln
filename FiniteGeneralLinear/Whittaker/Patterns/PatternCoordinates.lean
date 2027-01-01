module

public import FiniteGeneralLinear.Whittaker.Patterns.Pattern
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Data.Fintype.Card

/-! # Independent coordinates on ranked unipotent patterns

When every allowed root strictly increases a finite block index, the
supported matrices `1+A` have determinant one. Their allowed entries
therefore parameterize the actual pattern subgroup over the finite field.
These coordinates justify the changes of summation in the
Speh recursion.

## References

- Related root-pattern coordinates: Carmon2023, §4.1, root subgroups
and pattern subgroups.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.RootPattern

variable {F : Type*} [Field F] {n r : ℕ} (P : RootPattern n)

/-- The ordered coordinate pairs allowed by the root pattern. -/
abbrev Positions := {p : Fin n × Fin n // P.rel p.1 p.2}

/-- An explicit finite ranking for every closed irreflexive pattern. -/
def predecessors (x : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun y => P.rel y x)

/-- Grade a coordinate by the number of its predecessors in the root pattern. -/
def canonicalGrade (x : Fin n) : Fin (n + 1) :=
  ⟨(P.predecessors x).card, Nat.lt_succ_of_le
    ((Finset.card_le_card (Finset.subset_univ _)).trans_eq (Fintype.card_fin n))⟩

theorem canonicalGrade_strict (x y : Fin n) (hxy : P.rel x y) :
    P.canonicalGrade x < P.canonicalGrade y := by
  classical
  change (P.predecessors x).card < (P.predecessors y).card
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro z hz
    have hz' : P.rel z x := by simpa only [predecessors, Finset.mem_filter,
      Finset.mem_univ, true_and] using hz
    simp only [predecessors, Finset.mem_filter, Finset.mem_univ, true_and]
    exact P.trans hz' hxy
  · intro he
    have hy : x ∈ P.predecessors y := by simp [predecessors, hxy]
    rw [← he] at hy
    have hx : P.rel x x := by simpa only [predecessors, Finset.mem_filter,
      Finset.mem_univ, true_and] using hy
    exact P.irrefl x hx

/-- The matrix with entries prescribed by `f` on the pattern and zero at all other positions. -/
def coordinateMatrix (f : P.Positions → F) : Matrix (Fin n) (Fin n) F := by
  classical
  exact fun x y => if h : P.rel x y then f ⟨(x, y), h⟩ else 0

theorem coordinateMatrix_mem (f : P.Positions → F) : P.coordinateMatrix f ∈ P.algebra := by
  intro x y hxy
  simp [coordinateMatrix, hxy]

theorem coordinateMatrix_triangular (grade : Fin n → Fin r)
    (hgrade : ∀ x y, P.rel x y → grade x < grade y) (f : P.Positions → F) :
    (1 + P.coordinateMatrix f).BlockTriangular grade := by
  intro x y hxy
  have hne : x ≠ y := by rintro rfl; exact (lt_irrefl _ hxy)
  have hrel : ¬ P.rel x y := fun h => (not_lt_of_gt hxy) (hgrade x y h)
  simp [coordinateMatrix, hrel, hne]

theorem coordinateMatrix_det (grade : Fin n → Fin r)
    (hgrade : ∀ x y, P.rel x y → grade x < grade y) (f : P.Positions → F) :
    (1 + P.coordinateMatrix f).det = 1 := by
  rw [(P.coordinateMatrix_triangular grade hgrade f).det]
  apply Finset.prod_eq_one
  intro i _
  have he : (1 + P.coordinateMatrix f).toSquareBlock grade i = 1 := by
    ext x y
    have hxy : grade x.val = grade y.val := x.property.trans y.property.symm
    have hrel : ¬ P.rel x.val y.val := by
      intro h
      exact (ne_of_lt (hgrade x.val y.val h)) hxy
    simp [Matrix.toSquareBlock_def, coordinateMatrix, hrel,
      Matrix.one_apply, Subtype.ext_iff]
  rw [he, Matrix.det_one]

/-- Add the identity to a pattern-supported matrix, using a strictly increasing grade to prove
invertibility. -/
def coordinateUnit (grade : Fin n → Fin r)
    (hgrade : ∀ x y, P.rel x y → grade x < grade y) (f : P.Positions → F) :
    GeneralLinear n F :=
  ((Matrix.isUnit_iff_isUnit_det (1 + P.coordinateMatrix f)).mpr
    (by rw [P.coordinateMatrix_det grade hgrade]; exact isUnit_one)).unit

@[simp] theorem coordinateUnit_val (grade : Fin n → Fin r)
    (hgrade : ∀ x y, P.rel x y → grade x < grade y) (f : P.Positions → F) :
    (P.coordinateUnit grade hgrade f).val = 1 + P.coordinateMatrix f := IsUnit.unit_spec _

variable [Finite F]

/-- Every choice of the allowed entries gives an invertible pattern matrix. -/
def coordinateEquiv (grade : Fin n → Fin r)
    (hgrade : ∀ x y, P.rel x y → grade x < grade y) :
    (P.Positions → F) ≃ P.subgroup (F := F) where
  toFun f := ⟨P.coordinateUnit grade hgrade f, by
    apply (P.mem_subgroup _).mpr
    intro x y hxy
    simp [coordinateUnit_val, coordinateMatrix, hxy, Matrix.one_apply]⟩
  invFun g p := g.val.val p.val.1 p.val.2
  left_inv f := by
    funext p
    change (P.coordinateUnit grade hgrade f).val p.val.1 p.val.2 = f p
    rw [coordinateUnit_val]
    have hne : p.val.1 ≠ p.val.2 := by
      intro he
      exact P.irrefl p.val.1 (he ▸ p.property)
    simp [coordinateMatrix, p.property, hne]
  right_inv g := by
    apply Subtype.ext
    apply Units.ext
    ext x y
    change (P.coordinateUnit grade hgrade _).val x y = g.val.val x y
    rw [coordinateUnit_val]
    by_cases hxy : P.rel x y
    · have hne : x ≠ y := by rintro rfl; exact P.irrefl x hxy
      simp [coordinateMatrix, hxy, hne]
    · simp [coordinateMatrix, hxy, (P.mem_subgroup g.val).mp g.property x y hxy,
        Matrix.one_apply]

theorem card_subgroup (grade : Fin n → Fin r)
    (hgrade : ∀ x y, P.rel x y → grade x < grade y) :
    Nat.card (P.subgroup (F := F)) = Nat.card F ^ Nat.card P.Positions := by
  rw [← Nat.card_congr (P.coordinateEquiv (F := F) grade hgrade), Nat.card_fun]

end FiniteGeneralLinear.RootPattern
