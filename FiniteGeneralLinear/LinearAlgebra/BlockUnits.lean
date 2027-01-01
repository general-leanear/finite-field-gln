module

public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Algebra.Group.Units.Equiv

/-! # Rectangular shears as invertible block matrices

## References

- Related block shears in Carmon2023, §3.12, proof of Theorem 3.12;
CarmonZelingher2026, §3.3.2,
  proof of Theorem 3.19.
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {R I J K : Type*} [Ring R]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]

/-- An upper rectangular shear, with its explicit inverse. -/
def upperBlockUnit (X : Matrix I J R) : (Matrix (I ⊕ J) (I ⊕ J) R)ˣ where
  val := Matrix.fromBlocks 1 X 0 1
  inv := Matrix.fromBlocks 1 (-X) 0 1
  val_inv := by simp [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  inv_val := by simp [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]

/-- A lower rectangular shear, with its explicit inverse. -/
def lowerBlockUnit (X : Matrix J I R) : (Matrix (I ⊕ J) (I ⊕ J) R)ˣ where
  val := Matrix.fromBlocks 1 0 X 1
  inv := Matrix.fromBlocks 1 0 (-X) 1
  val_inv := by simp [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  inv_val := by simp [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]

@[simp] theorem upperBlockUnit_zero : upperBlockUnit (0 : Matrix I J R) = 1 := by
  apply Units.ext
  simp [upperBlockUnit, ← Matrix.fromBlocks_one]

@[simp] theorem lowerBlockUnit_zero : lowerBlockUnit (0 : Matrix J I R) = 1 := by
  apply Units.ext
  simp [lowerBlockUnit, ← Matrix.fromBlocks_one]

theorem upperBlockUnit_add (X Y : Matrix I J R) :
    upperBlockUnit (X + Y) = upperBlockUnit X * upperBlockUnit Y := by
  apply Units.ext
  simp [upperBlockUnit, Matrix.fromBlocks_multiply, add_comm]

theorem lowerBlockUnit_add (X Y : Matrix J I R) :
    lowerBlockUnit (X + Y) = lowerBlockUnit X * lowerBlockUnit Y := by
  apply Units.ext
  simp [lowerBlockUnit, Matrix.fromBlocks_multiply]

/-- Transport a matrix unit along a relabeling of the rows and columns. -/
def matrixUnitReindex (e : I ≃ K) : (Matrix I I R)ˣ ≃* (Matrix K K R)ˣ :=
  Units.mapEquiv (Matrix.reindexRingEquiv R e).toMulEquiv

@[simp] theorem matrixUnitReindex_entry (e : I ≃ K) (g : (Matrix I I R)ˣ) (i j : I) :
    (matrixUnitReindex e g).val (e i) (e j) = g.val i j := by
  change g.val (e.symm (e i)) (e.symm (e j)) = g.val i j
  simp

/-- An upper rectangular shear in arbitrary coordinates. -/
def upperBlockAt (e : I ⊕ J ≃ K) (X : Matrix I J R) : (Matrix K K R)ˣ :=
  matrixUnitReindex e (upperBlockUnit X)

/-- A lower rectangular shear in arbitrary coordinates. -/
def lowerBlockAt (e : I ⊕ J ≃ K) (X : Matrix J I R) : (Matrix K K R)ˣ :=
  matrixUnitReindex e (lowerBlockUnit X)

@[simp] theorem lowerBlockAt_inv (e : I ⊕ J ≃ K) (X : Matrix J I R) :
    (lowerBlockAt e X)⁻¹ = lowerBlockAt e (-X) := by
  unfold lowerBlockAt
  rw [← map_inv]
  exact congrArg (matrixUnitReindex e) (show (lowerBlockUnit X)⁻¹ = lowerBlockUnit (-X) from
    Units.ext rfl)

@[simp] theorem upperBlockAt_entry (e : I ⊕ J ≃ K) (X : Matrix I J R) (i j : I ⊕ J) :
    (upperBlockAt e X).val (e i) (e j) = Matrix.fromBlocks 1 X 0 1 i j :=
  matrixUnitReindex_entry e (upperBlockUnit X) i j

@[simp] theorem lowerBlockAt_entry (e : I ⊕ J ≃ K) (X : Matrix J I R) (i j : I ⊕ J) :
    (lowerBlockAt e X).val (e i) (e j) = Matrix.fromBlocks 1 0 X 1 i j :=
  matrixUnitReindex_entry e (lowerBlockUnit X) i j

end FiniteGeneralLinear
