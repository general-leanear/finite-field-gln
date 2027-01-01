module

public import FiniteGeneralLinear.LinearAlgebra.BlockUnits

/-! # Invertible upper block triangular matrices

## References

- Related block-matrix operations in Carmon2023, §3.12, proof of
Theorem 3.12 (Bruhat
  decomposition); CarmonZelingher2026, §3.3.2, proof of Theorem 3.19
  (root-exchange matrix
  calculations).
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {R I J K : Type*} [Ring R]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]

/-- The invertible block diagonal matrix with diagonal blocks `g` and `h`. -/
def blockDiagonalUnit (g : (Matrix I I R)ˣ) (h : (Matrix J J R)ˣ) :
    (Matrix (I ⊕ J) (I ⊕ J) R)ˣ where
  val := Matrix.fromBlocks g.val 0 0 h.val
  inv := Matrix.fromBlocks g.inv 0 0 h.inv
  val_inv := by simp [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  inv_val := by simp [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]

@[simp] theorem blockDiagonalUnit_one :
    blockDiagonalUnit (1 : (Matrix I I R)ˣ) (1 : (Matrix J J R)ˣ) = 1 := by
  apply Units.ext
  exact Matrix.fromBlocks_one

theorem blockDiagonalUnit_mul (g g' : (Matrix I I R)ˣ) (h h' : (Matrix J J R)ˣ) :
    blockDiagonalUnit g h * blockDiagonalUnit g' h' = blockDiagonalUnit (g * g') (h * h') := by
  apply Units.ext
  change Matrix.fromBlocks g.val 0 0 h.val * Matrix.fromBlocks g'.val 0 0 h'.val = _
  simp [Matrix.fromBlocks_multiply, blockDiagonalUnit]

/-- The invertible upper block triangular matrix with diagonal blocks `g`, `h` and upper-right
block `X`. -/
def blockTriangularUnit (g : (Matrix I I R)ˣ) (h : (Matrix J J R)ˣ) (X : Matrix I J R) :
    (Matrix (I ⊕ J) (I ⊕ J) R)ˣ :=
  blockDiagonalUnit g h * upperBlockUnit (g.inv * X)

@[simp] theorem blockTriangularUnit_val (g : (Matrix I I R)ˣ) (h : (Matrix J J R)ˣ)
    (X : Matrix I J R) :
    (blockTriangularUnit g h X).val = Matrix.fromBlocks g.val X 0 h.val := by
  change Matrix.fromBlocks g.val 0 0 h.val * Matrix.fromBlocks 1 (g.inv * X) 0 1 = _
  simp [Matrix.fromBlocks_multiply, ← Matrix.mul_assoc]

theorem blockTriangularUnit_mul (g g' : (Matrix I I R)ˣ) (h h' : (Matrix J J R)ˣ)
    (X Y : Matrix I J R) :
    blockTriangularUnit g h X * blockTriangularUnit g' h' Y =
      blockTriangularUnit (g * g') (h * h') (g.val * Y + X * h'.val) := by
  apply Units.ext
  change (blockTriangularUnit g h X).val * (blockTriangularUnit g' h' Y).val = _
  simp [blockTriangularUnit_val, Matrix.fromBlocks_multiply]

/-- Transport an invertible upper block triangular matrix to the coordinates specified by `e`. -/
def blockTriangularAt (e : I ⊕ J ≃ K)
    (g : (Matrix I I R)ˣ) (h : (Matrix J J R)ˣ) (X : Matrix I J R) : (Matrix K K R)ˣ :=
  matrixUnitReindex e (blockTriangularUnit g h X)

@[simp] theorem blockTriangularAt_entry (e : I ⊕ J ≃ K)
    (g : (Matrix I I R)ˣ) (h : (Matrix J J R)ˣ) (X : Matrix I J R) (i j : I ⊕ J) :
    (blockTriangularAt e g h X).val (e i) (e j) = Matrix.fromBlocks g.val X 0 h.val i j := by
  rw [blockTriangularAt, matrixUnitReindex_entry, blockTriangularUnit_val]

theorem blockTriangularAt_mul (e : I ⊕ J ≃ K)
    (g g' : (Matrix I I R)ˣ) (h h' : (Matrix J J R)ˣ) (X Y : Matrix I J R) :
    blockTriangularAt e g h X * blockTriangularAt e g' h' Y =
      blockTriangularAt e (g * g') (h * h') (g.val * Y + X * h'.val) := by
  rw [blockTriangularAt, blockTriangularAt, ← map_mul, blockTriangularUnit_mul]
  rfl

end FiniteGeneralLinear
