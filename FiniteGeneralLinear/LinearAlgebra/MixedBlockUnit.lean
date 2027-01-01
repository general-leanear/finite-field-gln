module

public import FiniteGeneralLinear.LinearAlgebra.BlockTriangularUnits
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Invertible block matrices with different row and column partitions

## References

- Related unequal-rank open-cell matrix calculation: SoudryZelingher2023, §3D, Theorem 3.14.
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {R I J K : Type*} [Ring R]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]

/-- The mixed block matrix `[Y,I; x,0]`, where `x` is invertible. -/
def mixedBlockUnit (e : J ⊕ I ≃ K) (f : I ⊕ J ≃ K)
    (Y : Matrix J I R) (x : (Matrix I I R)ˣ) : (Matrix K K R)ˣ where
  val := (Matrix.fromBlocks Y 1 x.val 0).submatrix e.symm f.symm
  inv := (Matrix.fromBlocks 0 x.inv 1 (-Y * x.inv)).submatrix f.symm e.symm
  val_inv := by
    rw [Matrix.submatrix_mul_equiv]
    simp [Matrix.fromBlocks_multiply, ← Matrix.mul_assoc, ← Matrix.fromBlocks_one]
  inv_val := by
    rw [Matrix.submatrix_mul_equiv]
    simp [Matrix.fromBlocks_multiply, Matrix.mul_assoc, ← Matrix.fromBlocks_one]

@[simp] theorem mixedBlockUnit_entry (e : J ⊕ I ≃ K) (f : I ⊕ J ≃ K)
    (Y : Matrix J I R) (x : (Matrix I I R)ˣ) (i : J ⊕ I) (j : I ⊕ J) :
    (mixedBlockUnit e f Y x).val (e i) (f j) = Matrix.fromBlocks Y 1 x.val 0 i j := by
  simp [mixedBlockUnit]

theorem mixedBlockUnit_upper (e : J ⊕ I ≃ K) (f : I ⊕ J ≃ K)
    (Y : Matrix J I R) (x : (Matrix I I R)ˣ) :
    mixedBlockUnit e f Y x = blockTriangularAt e 1 1 (Y * x.inv) * mixedBlockUnit e f 0 x := by
  apply Units.ext
  apply Matrix.submatrix_injective e.surjective f.surjective
  change _ = ((blockTriangularAt e 1 1 (Y * x.inv)).val *
    (mixedBlockUnit e f 0 x).val).submatrix e f
  rw [← Matrix.submatrix_mul_equiv _ _ _ e]
  have hleft : (blockTriangularAt e 1 1 (Y * x.inv)).val.submatrix e e =
      Matrix.fromBlocks 1 (Y * x.inv) 0 1 :=
    funext fun i => funext fun j => blockTriangularAt_entry e 1 1 (Y * x.inv) i j
  have hright (Z : Matrix J I R) : (mixedBlockUnit e f Z x).val.submatrix e f =
      Matrix.fromBlocks Z 1 x.val 0 :=
    funext fun i => funext fun j => mixedBlockUnit_entry e f Z x i j
  dsimp only
  rw [hleft, hright Y, hright 0, Matrix.fromBlocks_multiply]
  simp [Matrix.mul_assoc]

end FiniteGeneralLinear
