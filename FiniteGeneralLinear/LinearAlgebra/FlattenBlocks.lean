module

public import Mathlib.Data.Matrix.Composition
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # Flattening a square matrix of equal-sized square blocks

## References

- Related block-coordinate identifications in CarmonZelingher2026,
§3.3.2, proof of Theorem 3.19.
-/

@[expose] public section

namespace FiniteGeneralLinear

variable (R : Type*) [Semiring R] (k c : ℕ)

/-- Flatten a square matrix of square blocks into a single matrix using consecutive product
coordinates. -/
def flattenBlocks : Matrix (Fin k) (Fin k) (Matrix (Fin c) (Fin c) R) ≃+*
    Matrix (Fin (k * c)) (Fin (k * c)) R :=
  (Matrix.compRingEquiv (Fin k) (Fin c) R).trans
    (Matrix.reindexRingEquiv R finProdFinEquiv)

/-- Flattening a block matrix sends each pair of block and internal indices to the corresponding
matrix entry. -/
@[simp] theorem flattenBlocks_apply
    (A : Matrix (Fin k) (Fin k) (Matrix (Fin c) (Fin c) R)) (i j : Fin k) (a b : Fin c) :
    flattenBlocks R k c A (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) = A i j a b := by
  simp [flattenBlocks, Matrix.compRingEquiv, Matrix.comp, Matrix.reindexRingEquiv]
  rfl

end FiniteGeneralLinear
