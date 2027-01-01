module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # The three-block matrix identity for standard operators

Rows and columns use their respective block orders. This makes the identity
independent of ambient coordinate casts and permits blocks of size zero.
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {R I J K : Type*} [Semiring R]
  [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- The two-block standard kernel, with source rows and target columns. -/
def swapKernel (X : Matrix I J R) : Matrix (J ⊕ I) (I ⊕ J) R :=
  Matrix.fromBlocks 0 1 1 X

/-- The block matrix exchanging the last two coordinate blocks with the shear determined by `X`. -/
def lastKernel (X : Matrix K J R) : Matrix (I ⊕ J ⊕ K) (I ⊕ K ⊕ J) R :=
  Matrix.fromBlocks 1 0 0 (swapKernel X)

/-- The block matrix exchanging the first two coordinate blocks with the shear determined by `Y`. -/
def firstKernel (Y : Matrix K I R) : Matrix (I ⊕ K ⊕ J) (K ⊕ I ⊕ J) R :=
  (Matrix.fromBlocks (swapKernel Y) 0 0 1).submatrix
    (Equiv.sumAssoc I K J).symm (Equiv.sumAssoc K I J).symm

/-- The block matrix moving the last coordinate block to the front with both shears `Y` and `X`. -/
def combinedKernel (Y : Matrix K I R) (X : Matrix K J R) :
    Matrix (I ⊕ J ⊕ K) (K ⊕ I ⊕ J) R :=
  (swapKernel (Matrix.fromCols Y X)).submatrix (Equiv.sumAssoc I J K).symm id

/-- Moving the last block past two blocks is the product of the two adjacent moves.

Reference: Related three-block matrix factorization in SoudryZelingher2023, §3C, proof of Theorem
3.9; Math738Lectures, Chapter 8, proof of the multiplicativity theorem.
-/
theorem lastKernel_mul_firstKernel (Y : Matrix K I R) (X : Matrix K J R) :
    lastKernel X * firstKernel Y = combinedKernel Y X := by
  ext i j
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp [lastKernel, firstKernel, combinedKernel, swapKernel, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.one_apply]

end FiniteGeneralLinear
