module

public import FiniteGeneralLinear.Core.PermutationPoincare
public import Mathlib.Algebra.Ring.GeomSum

/-! # Integral bounds for the permutation Poincaré normalizer

Multiplying each geometric factor by `q - 1` gives the product of
`q^j - 1`. When `q > 2` and there are at least two positions, this
product is strictly greater than its final factor.

## References

- Carmon2023, Theorem 5.28, the dimension obstruction.
-/

@[expose] public section
namespace FiniteGeneralLinear.Permutation

theorem poincare_mul_pred_pow_succ (q n : ℕ) (hq : 1 ≤ q) :
    poincare (n + 1) q * (q - 1) ^ (n + 1) =
      (poincare n q * (q - 1) ^ n) * (q ^ (n + 1) - 1) := by
  have hg : (∑ i : Fin (n + 1), q ^ i.val) * (q - 1) = q ^ (n + 1) - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => q ^ i), geom_sum_mul_of_one_le hq]
  rw [poincare_succ, pow_succ]
  calc
    _ = (poincare n q * (q - 1) ^ n) *
        ((∑ i : Fin (n + 1), q ^ i.val) * (q - 1)) := by ring
    _ = _ := by rw [hg]

theorem poincare_nat_ge_one (q n : ℕ) : 1 ≤ poincare n q := by
  classical
  calc
    1 = q ^ length (1 : Equiv.Perm (Fin n)) := by rw [length_one, pow_zero]
    _ ≤ ∑ w : Equiv.Perm (Fin n), q ^ length w :=
      Finset.single_le_sum (fun (w : Equiv.Perm (Fin n)) _ => Nat.zero_le (q ^ length w))
        (Finset.mem_univ (1 : Equiv.Perm (Fin n)))

theorem poincare_mul_pred_pow_lower (q n : ℕ) (hq : 2 ≤ q) :
    q - 1 ≤ poincare (n + 1) q * (q - 1) ^ (n + 1) := by
  have hp : 1 ≤ poincare (n + 1) q := poincare_nat_ge_one q (n + 1)
  have hpow : q - 1 ≤ (q - 1) ^ (n + 1) :=
    le_self_pow₀ (by omega : 1 ≤ q - 1) (by omega : n + 1 ≠ 0)
  nlinarith

/-- Above parameter two, the cleared normalizer exceeds its final geometric factor. -/
theorem poincare_mul_pred_pow_gt (q n : ℕ) (hq : 2 < q) :
    q ^ (n + 2) - 1 < poincare (n + 2) q * (q - 1) ^ (n + 2) := by
  rw [poincare_mul_pred_pow_succ q (n + 1) (by omega)]
  change q ^ (n + 2) - 1 <
    (poincare (n + 1) q * (q - 1) ^ (n + 1)) * (q ^ (n + 2) - 1)
  have hl := poincare_mul_pred_pow_lower q n (by omega)
  have hpow : 1 < q ^ (n + 2) := one_lt_pow₀ (by omega : 1 < q) (by omega : n + 2 ≠ 0)
  have ha : 1 < poincare (n + 1) q * (q - 1) ^ (n + 1) := by omega
  have hb : 0 < q ^ (n + 2) - 1 := by omega
  simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right ha hb

/-- Clearing the geometric denominators gives the product of `q^j - 1`. -/
theorem poincare_mul_pred_pow_product (q n : ℕ) (hq : 1 ≤ q) :
    poincare n q * (q - 1) ^ n = ∏ i : Fin n, (q ^ (i.val + 1) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [poincare_mul_pred_pow_succ q n hq, ih, Fin.prod_univ_castSucc]
    rfl

end FiniteGeneralLinear.Permutation
