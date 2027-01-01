module

public import FiniteGeneralLinear.Whittaker.Characters.Unipotent
public import FiniteGeneralLinear.FiniteGroup.Fourier.VectorFourier

/-! # Independent entries in the maximal unipotent group

## References

- Related unipotent block coordinates: Carmon2023, §4.1, root and
pattern subgroups;
  Math738Lectures, Chapter 6, Whittaker-vector construction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F : Type*} [Field F] {n : ℕ}

/-- Strictly upper triangular coordinate positions in an `n × n` matrix. -/
abbrev StrictUpper (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- The unitriangular matrix with the prescribed strictly upper entries. -/
def upperCoordinateMatrix (x : StrictUpper n → F) : Matrix (Fin n) (Fin n) F :=
  fun i j => if h : i < j then x ⟨(i, j), h⟩ else if i = j then 1 else 0

@[simp] theorem upperCoordinateMatrix_above (x : StrictUpper n → F) (i j : Fin n)
    (h : i < j) : upperCoordinateMatrix x i j = x ⟨(i, j), h⟩ := by
  simp [upperCoordinateMatrix, h]

@[simp] theorem upperCoordinateMatrix_diag (x : StrictUpper n → F) (i : Fin n) :
    upperCoordinateMatrix x i i = 1 := by simp [upperCoordinateMatrix]

theorem upperCoordinateMatrix_below (x : StrictUpper n → F) (i j : Fin n)
    (h : j < i) : upperCoordinateMatrix x i j = 0 := by
  simp [upperCoordinateMatrix, not_lt_of_gt h, ne_of_gt h]

theorem upperCoordinateMatrix_det (x : StrictUpper n → F) :
    Matrix.det (upperCoordinateMatrix x) = 1 := by
  rw [Matrix.det_of_isUpperTriangular (fun i j h => upperCoordinateMatrix_below x i j h)]
  simp

/-- Coordinates as an element of the upper unipotent group. -/
def upperCoordinates (x : StrictUpper n → F) : upperUnipotent (F := F) n :=
  ⟨((Matrix.isUnit_iff_isUnit_det (upperCoordinateMatrix x)).mpr
      (by rw [upperCoordinateMatrix_det]; exact isUnit_one)).unit,
    (mem_upperUnipotent_iff _).mpr (by
      rw [IsUnit.unit_spec]
      exact ⟨upperCoordinateMatrix_below x, upperCoordinateMatrix_diag x⟩)⟩

@[simp] theorem upperCoordinates_val (x : StrictUpper n → F) :
    (upperCoordinates x).val.val = upperCoordinateMatrix x := IsUnit.unit_spec _

/-- Strictly upper entries are independent coordinates, as finite sets. -/
def upperCoordinatesEquiv : (StrictUpper n → F) ≃ upperUnipotent (F := F) n where
  toFun := upperCoordinates
  invFun u p := u.val.val p.val.1 p.val.2
  left_inv x := by
    funext p
    simp [p.property]
  right_inv u := by
    apply Subtype.ext
    apply Units.ext
    rw [upperCoordinates_val]
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · exact upperCoordinateMatrix_above _ i j h
    · simp
    · rw [upperCoordinateMatrix_below _ i j h, upperUnipotent_below u i j h]

theorem trace_upperCoordinateMatrix_mul (x : StrictUpper n → F)
    (A : Matrix (Fin n) (Fin n) F) :
    Matrix.trace (upperCoordinateMatrix x * A) = Matrix.trace A +
      ∑ p : StrictUpper n, x p * A p.val.2 p.val.1 := by
  have he (i j : Fin n) : upperCoordinateMatrix x i j * A j i =
      (if i = j then A i i else 0) +
        (if h : i < j then x ⟨(i, j), h⟩ * A j i else 0) := by
    by_cases h : i < j
    · simp [upperCoordinateMatrix, h, ne_of_lt h]
    · simp [upperCoordinateMatrix, h]
      split_ifs with hij <;> simp_all
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, he, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  calc
    _ = ∑ p : Fin n × Fin n, if h : p.1 < p.2 then
        x ⟨p, h⟩ * A p.2 p.1 else 0 := (Fintype.sum_prod_type _).symm
    _ = _ := by
      symm
      apply Fintype.sum_of_injective (fun p : StrictUpper n => p.val) Subtype.val_injective
      · intro p hp
        have hn : ¬p.1 < p.2 := fun h => hp ⟨⟨p, h⟩, rfl⟩
        simp [hn]
      · intro p
        simp [p.property]

theorem simpleRootSum_upperCoordinates (x : StrictUpper n → F) :
    simpleRootSum (upperCoordinates x).val.val =
      ∑ p : StrictUpper n, x p * (if p.val.1.val + 1 = p.val.2.val then 1 else 0) := by
  let e : SimpleRoots n → StrictUpper n := fun p =>
    ⟨p.val, by have := p.property; change p.val.1.val < p.val.2.val; omega⟩
  have he : Function.Injective e := fun p q h =>
    Subtype.ext (congrArg (fun z : StrictUpper n => z.val) h)
  rw [upperCoordinates_val]
  unfold simpleRootSum
  apply Fintype.sum_of_injective e he
  · intro p hp
    have hn : p.val.1.val + 1 ≠ p.val.2.val := by
      intro h
      exact hp ⟨⟨p.val, h⟩, rfl⟩
    simp [hn]
  · intro p
    change upperCoordinateMatrix x p.val.1 p.val.2 =
      x (e p) * (if p.val.1.val + 1 = p.val.2.val then 1 else 0)
    rw [upperCoordinateMatrix_above _ _ _ (e p).property]
    simp only [p.property, ite_true, mul_one]

end FiniteGeneralLinear.Whittaker
