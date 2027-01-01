module

public import FiniteGeneralLinear.Core.PermutationLength

/-! # The inversion generating function of finite permutations

Inserting the first value of a permutation adds exactly that many
inversions. This gives the product of finite geometric sums for the
Poincaré polynomial of the symmetric group.

## References

- Carmon2023, §5.3, the Poincaré normalizers preceding Corollary
5.27.
-/

@[expose] public section

namespace FiniteGeneralLinear.Permutation

variable {n : ℕ}

/-- The inversion count as a sum over pairs of positions. -/
theorem length_eq_sum (w : Equiv.Perm (Fin n)) :
    length w = ∑ a : Fin n, ∑ b : Fin n,
      if a < b ∧ w b < w a then 1 else 0 := by
  unfold length inversions
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]

private theorem sum_lt_castSucc (i : Fin (n + 2)) :
    (∑ j : Fin (n + 1), if j.castSucc < i then 1 else 0) = i.val := by
  change (∑ j : Fin (n + 1), if j.val < i.val then 1 else 0) = i.val
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if j < i.val then 1 else 0),
    ← Finset.card_filter]
  have hf : (Finset.range (n + 1)).filter (fun j => j < i.val) = Finset.range i.val := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    have hi := i.isLt
    omega
  rw [hf, Finset.card_range]

/-- Inserting the first value adds its value to the inversion count. -/
theorem length_decomposeFin'Symm (i : Fin (n + 2)) (σ : Equiv.Perm (Fin (n + 1))) :
    length (Equiv.Perm.decomposeFin'Symm i σ) = i.val + length σ := by
  have hz : (∑ b : Fin (n + 2),
      if (0 : Fin (n + 2)) < b ∧
          Equiv.Perm.decomposeFin'Symm i σ b < Equiv.Perm.decomposeFin'Symm i σ 0 then
        1 else 0) = i.val := by
    rw [Fin.sum_univ_succ]
    simp only [lt_self_iff_false, false_and, ite_false, zero_add, Fin.succ_pos,
      true_and, Equiv.Perm.decomposeFin'Symm_zero, Equiv.Perm.decomposeFin'Symm_succ,
      Fin.succAbove_lt_iff_castSucc_lt]
    rw [Equiv.sum_comp σ (fun j => if j.castSucc < i then 1 else 0)]
    exact sum_lt_castSucc i
  rw [length_eq_sum, Fin.sum_univ_succ, hz, length_eq_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Fin.sum_univ_succ]
  simp only [Fin.not_lt_zero, false_and, ite_false, zero_add, Fin.succ_lt_succ_iff,
    Equiv.Perm.decomposeFin'Symm_succ, Fin.succAbove_lt_succAbove_iff]

variable {R : Type*} [CommSemiring R]

/-- The inversion generating function of permutations of `Fin n`. -/
noncomputable def poincare (n : ℕ) (x : R) : R :=
  ∑ w : Equiv.Perm (Fin n), x ^ length w

@[simp] theorem poincare_zero (x : R) : poincare 0 x = 1 := by
  classical
  have hw (w : Equiv.Perm (Fin 0)) : w = 1 := Subsingleton.elim _ _
  simp [poincare, hw]

@[simp] theorem poincare_one (x : R) : poincare 1 x = 1 := by
  classical
  have hw (w : Equiv.Perm (Fin 1)) : w = 1 := Subsingleton.elim _ _
  simp [poincare, hw]

theorem poincare_add_two (n : ℕ) (x : R) :
    poincare (n + 2) x = (∑ i : Fin (n + 2), x ^ i.val) * poincare (n + 1) x := by
  classical
  unfold poincare
  rw [← Equiv.sum_comp (Equiv.Perm.decomposeFin' (n := n)).symm]
  simp only [Fintype.sum_prod_type, Equiv.Perm.decomposeFin'_symm,
    length_decomposeFin'Symm, pow_add, ← Finset.mul_sum, ← Finset.sum_mul]

theorem poincare_succ (n : ℕ) (x : R) :
    poincare (n + 1) x = poincare n x * (∑ i : Fin (n + 1), x ^ i.val) := by
  cases n with
  | zero => simp
  | succ n => rw [poincare_add_two, mul_comm]

/-- The Poincaré polynomial is a product of finite geometric sums. -/
theorem poincare_product (n : ℕ) (x : R) :
    poincare n x = ∏ j : Fin n, ∑ i : Fin (j.val + 1), x ^ i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [poincare_succ, ih, Fin.prod_univ_castSucc]
    rfl

variable {K : Type*} [Field K]

private theorem geometric_sum_inv (n : ℕ) (x : K) (hx : x ≠ 0) :
    (∑ i : Fin (n + 1), (x⁻¹) ^ i.val) =
      (x ^ n)⁻¹ * (∑ i : Fin (n + 1), x ^ i.val) := by
  classical
  apply (mul_left_injective₀ (pow_ne_zero n hx))
  change _ * x ^ n = _ * x ^ n
  rw [mul_assoc, mul_comm (∑ i : Fin (n + 1), x ^ i.val), ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero n hx), one_mul, Finset.sum_mul]
  calc
    _ = ∑ i : Fin (n + 1), x ^ (n - i.val) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [inv_pow, mul_comm, ← pow_sub₀ _ hx (by omega : i.val ≤ n)]
    _ = _ := by simpa only [Fin.revPerm_apply, Fin.val_rev, Nat.add_sub_add_right] using
      Equiv.sum_comp Fin.revPerm (fun i : Fin (n + 1) => x ^ i.val)

/-- Inverting the parameter reverses the Poincaré polynomial. -/
theorem poincare_inv (n : ℕ) (x : K) (hx : x ≠ 0) :
    poincare n x⁻¹ = (x ^ n.choose 2)⁻¹ * poincare n x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [poincare_succ, poincare_succ, ih, geometric_sum_inv n x hx,
      Nat.choose_succ_succ, Nat.choose_one_right, pow_add, mul_inv_rev]
    ring

end FiniteGeneralLinear.Permutation
