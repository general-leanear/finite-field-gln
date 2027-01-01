module

public import FiniteGeneralLinear.Whittaker.Characters.UnipotentRecursion

/-! # Removing the first row and column of an upper unipotent matrix

## References

- Related first-corner support in Whittaker vectors: Carmon2023,
§4.1, root subgroups;
  Math738Lectures, Lemma 6.3.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F : Type*} [Field F] {n : ℕ}

theorem unipotent_first_column (u : upperUnipotent (F := F) (n + 1)) (i : Fin (n + 1)) :
    u.val.val i 0 = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) i 0 := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · rw [upperUnipotent_below u i.succ 0 (by simp)]
    simp

theorem unipotent_succ_corner_mul (u v : upperUnipotent (F := F) (n + 1)) :
    (u.val.val * v.val.val).submatrix Fin.succ Fin.succ =
      u.val.val.submatrix Fin.succ Fin.succ * v.val.val.submatrix Fin.succ Fin.succ := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ]
  rw [unipotent_first_column]
  simp

/-- The invertible lower-right corner of an upper unipotent matrix. -/
def unipotentDropFirstUnit (u : upperUnipotent (F := F) (n + 1)) : GeneralLinear n F where
  val := u.val.val.submatrix Fin.succ Fin.succ
  inv := (u⁻¹).val.val.submatrix Fin.succ Fin.succ
  val_inv := by
    rw [← unipotent_succ_corner_mul]
    change (u.val.val * u.val.inv).submatrix _ _ = _
    rw [u.val.val_inv]
    ext i j
    simp [Matrix.submatrix, Matrix.one_apply]
  inv_val := by
    rw [← unipotent_succ_corner_mul]
    change (u.val.inv * u.val.val).submatrix _ _ = _
    rw [u.val.inv_val]
    ext i j
    simp [Matrix.submatrix, Matrix.one_apply]

@[simp] theorem unipotentDropFirstUnit_entry (u : upperUnipotent (F := F) (n + 1))
    (i j : Fin n) : (unipotentDropFirstUnit u).val i j = u.val.val i.succ j.succ := rfl

end FiniteGeneralLinear.Whittaker
