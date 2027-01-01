module

public import FiniteGeneralLinear.LinearAlgebra.MixedBlockUnit
public import FiniteGeneralLinear.LinearAlgebra.ThreeBlockKernel

/-! # The rectangular open-cell matrix identity -/

@[expose] public section

namespace FiniteGeneralLinear

variable {R I J : Type*} [Ring R]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The parabolic factor with pivot block `x` and rectangular parameter `Y` in the unequal-rank
cell calculation. -/
def unequalCellParabolicMatrix (Y : Matrix J I R) (x : (Matrix I I R)ˣ) :
    Matrix (I ⊕ J ⊕ I) (I ⊕ I ⊕ J) R :=
  Matrix.fromBlocks (-x.inv) (Matrix.fromCols 1 0) 0 (Matrix.fromBlocks Y 1 x.val 0)

/-- The lower block unipotent matrix with off-diagonal blocks `Y` and `X` in the unequal-rank
cell. -/
def unequalLowerMatrix (Y : Matrix J I R) (X : Matrix I I R) :
    Matrix (I ⊕ J ⊕ I) (I ⊕ J ⊕ I) R :=
  Matrix.fromBlocks 1 0 (Matrix.fromRows Y X) 1

/-- The corrected unequal-rank decomposition, with all three blocks explicit.

Reference: Related unequal-rank open-cell matrix calculation: SoudryZelingher2023, §3D, Theorem
3.14.
-/
theorem unequalCellParabolicMatrix_mul_kernel (Y : Matrix J I R) (x : (Matrix I I R)ˣ) :
    (unequalCellParabolicMatrix Y x * swapKernel (Matrix.fromRows x.inv (-Y * x.inv))).submatrix
        id (Equiv.sumAssoc I J I).symm =
      unequalLowerMatrix Y x.val := by
  ext i j
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp [unequalCellParabolicMatrix, swapKernel, unequalLowerMatrix,
      Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromCols, Matrix.fromRows,
      Matrix.one_apply]
  all_goals simp [Sum.elim, ← Matrix.mul_apply, ← Matrix.one_apply]

end FiniteGeneralLinear
