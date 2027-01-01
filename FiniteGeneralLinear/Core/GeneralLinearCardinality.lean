module

public import FiniteGeneralLinear.Core.MatrixGroups
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-! # The order of the finite general linear group

The column-counting formula gives a recursion in the rank. Factoring its
powers of the field size gives the product with factors `q^j - 1`.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F : Type*} [Field F] [Finite F]

/-- Adding a nonzero first column gives the usual general-linear-group recursion. -/
theorem card_generalLinear_succ (n : ℕ) :
    Nat.card (GeneralLinear (n + 1) F) =
      (Nat.card F ^ (n + 1) - 1) * Nat.card F ^ n * Nat.card (GeneralLinear n F) := by
  let := Fintype.ofFinite F
  rw [Matrix.card_GL_field, Matrix.card_GL_field, Nat.card_eq_fintype_card,
    Fin.prod_univ_succ]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ]
  have hf (i : Fin n) :
      Fintype.card F ^ (n + 1) - Fintype.card F ^ (i.val + 1) =
        Fintype.card F * (Fintype.card F ^ n - Fintype.card F ^ i.val) := by
    simp only [pow_succ, Nat.mul_sub_left_distrib, mul_comm]
  simp_rw [hf]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_assoc]

/-- In dimension at least two, the order of the general linear group is divisible by the
order of its finite ground field. -/
theorem card_field_dvd_card_generalLinear {n : ℕ} (hn : 2 ≤ n) :
    Nat.card F ∣ Nat.card (GeneralLinear n F) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hpow : Nat.card F ∣ Nat.card F ^ m := dvd_pow_self _ (by omega)
  obtain ⟨c, hc⟩ := hpow
  refine ⟨(Nat.card F ^ (m + 1) - 1) * c * Nat.card (GeneralLinear m F), ?_⟩
  rw [card_generalLinear_succ, hc]
  ring

/-- The general-linear-group order as a power of the field size times a finite product. -/
theorem card_generalLinear_product (n : ℕ) :
    Nat.card (GeneralLinear n F) =
      Nat.card F ^ n.choose 2 * ∏ i : Fin n, (Nat.card F ^ (i.val + 1) - 1) := by
  induction n with
  | zero =>
    let := Fintype.ofFinite F
    rw [Matrix.card_GL_field]
    simp
  | succ n ih =>
    rw [card_generalLinear_succ, ih, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.choose_succ_succ,
      Nat.choose_one_right, pow_add]
    ring

end FiniteGeneralLinear
