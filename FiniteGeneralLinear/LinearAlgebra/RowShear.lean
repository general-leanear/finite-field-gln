module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic

/-! # Matrices supported on one row and their unipotent shears

## References

- Related row elimination in Carmon2023, §3.12, proof of Theorem
3.12; CarmonZelingher2026,
  §3.3.2, proof of Theorem 3.19.
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {R I J K : Type*} [Fintype I] [DecidableEq I]

/-- The matrix supported on row `p`, whose entries on that row are the vector `a`. -/
def rowMatrix [Zero R] (p : I) (a : J → R) : Matrix I J R :=
  fun i j => if i = p then a j else 0

omit [Fintype I] in
@[simp] theorem rowMatrix_apply [Zero R] (p : I) (a : J → R) (i : I) (j : J) :
    rowMatrix p a i j = if i = p then a j else 0 := rfl

variable [Ring R]

theorem rowMatrix_mul_rowMatrix (p : I) (a b : I → R) :
    rowMatrix p a * rowMatrix p b = rowMatrix p (fun j => a p * b j) := by
  ext i j
  by_cases hi : i = p <;> simp [rowMatrix, Matrix.mul_apply, hi, mul_ite]

omit [Fintype I] in
theorem rowMatrix_mul [Fintype J] (p : I) (a : J → R) (M : Matrix J K R) :
    rowMatrix p a * M = rowMatrix p (Matrix.vecMul a M) := by
  ext i j
  by_cases hi : i = p <;> simp [rowMatrix, Matrix.mul_apply, Matrix.vecMul, dotProduct, hi]

theorem mul_rowMatrix (p : I) (a : J → R) (M : Matrix K I R) (i : K) (j : J) :
    (M * rowMatrix p a) i j = M i p * a j := by
  simp [rowMatrix, Matrix.mul_apply, mul_ite]

theorem rowMatrix_sq_eq_zero (p : I) (a : I → R) (ha : a p = 0) :
    rowMatrix p a * rowMatrix p a = 0 := by
  rw [rowMatrix_mul_rowMatrix]
  ext i j
  simp [rowMatrix, ha]

/-- Add a row vector whose pivot entry is zero to the identity matrix. -/
def rowShearUnit (p : I) (a : I → R) (ha : a p = 0) : (Matrix I I R)ˣ where
  val := 1 + rowMatrix p a
  inv := 1 - rowMatrix p a
  val_inv := by
    simp [add_mul, mul_sub, rowMatrix_sq_eq_zero p a ha]
  inv_val := by
    simp [sub_mul, mul_add, rowMatrix_sq_eq_zero p a ha]

end FiniteGeneralLinear
