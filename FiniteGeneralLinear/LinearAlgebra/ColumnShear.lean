module

public import FiniteGeneralLinear.LinearAlgebra.RowShear
public import FiniteGeneralLinear.Core.MatrixGroups

/-! # Elementary column shears over the coefficient field

## References

- Related row and column elimination in Carmon2023, §3.12, proof of
Theorem 3.12;
  CarmonZelingher2026, §3.3.2, proof of Theorem 3.19.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F : Type*} [Field F] {n : ℕ}

/-- The column analogue of the elementary row shear. -/
def columnShearUnit (p : Fin n) (a : Fin n → F) (ha : a p = 0) : GeneralLinear n F := by
  let u := rowShearUnit p a ha
  exact ⟨u.val.transpose, u.inv.transpose,
    by rw [← Matrix.transpose_mul, u.inv_val, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, u.val_inv, Matrix.transpose_one]⟩

theorem columnShearUnit_entry (p : Fin n) (a : Fin n → F) (ha : a p = 0)
    (i j : Fin n) :
    (columnShearUnit p a ha).val i j =
      (if i = j then 1 else 0) + if j = p then a i else 0 := by
  change (1 + rowMatrix p a) j i = _
  simp only [Matrix.add_apply, Matrix.one_apply, rowMatrix_apply]
  by_cases hij : i = j
  · subst j; rfl
  · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]

@[simp] theorem columnShearUnit_zero (p : Fin n) :
    columnShearUnit (F := F) p 0 (by rfl) = 1 := by
  apply Units.ext
  ext i j
  simp [columnShearUnit_entry, Matrix.one_apply]

theorem columnShearUnit_add (p : Fin n) (a b : Fin n → F)
    (ha : a p = 0) (hb : b p = 0) :
    columnShearUnit p (a + b) (by simp [ha, hb]) =
      columnShearUnit p a ha * columnShearUnit p b hb := by
  apply Units.ext
  change (1 + rowMatrix p (a + b)).transpose =
    (1 + rowMatrix p a).transpose * (1 + rowMatrix p b).transpose
  rw [← Matrix.transpose_mul]
  have he : rowMatrix p b * rowMatrix p a = 0 := by
    rw [rowMatrix_mul_rowMatrix]
    ext i j
    simp [rowMatrix, hb]
  rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, he, add_zero]
  congr 1
  ext i j
  simp only [Matrix.add_apply, rowMatrix_apply, Pi.add_apply]
  split_ifs <;> simp [add_comm, add_left_comm, add_assoc]

end FiniteGeneralLinear
