module

public import FiniteGeneralLinear.Core.Compositions

/-!
# Extremal compositions for dominance

The observations at the end of §2.2: `(1^n)` is smallest, `(n)` is largest,
and a rectangle `(a^b)` dominates exactly the compositions whose parts are at
most `a`.

## References

- Carmon2023, §2.2, Definitions 2.11–2.12 and the
rectangular-partition criterion following
  Definition 2.12.
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {n : ℕ}

@[simp]
theorem mem_sorted_blocks (μ : Composition n) (x : ℕ) :
    x ∈ (sorted μ).blocks ↔ x ∈ μ.blocks := by
  simp [sorted, ordered, partitionOf]

theorem rectangular_isPartition (m r : ℕ) (hm : 0 < m) : IsPartition (rectangular m r hm) := by
  change (List.replicate r m).SortedGE
  apply List.Pairwise.sortedGE
  simp

private theorem take_sum_le_total (μ : Composition n) (t : ℕ) :
    (μ.blocks.take t).sum ≤ n := by
  have h := List.sum_take_add_sum_drop μ.blocks t
  rw [μ.blocks_sum] at h
  omega

private theorem take_sum_le_mul (μ : Composition n) (m t : ℕ)
    (h : ∀ x ∈ μ.blocks, x ≤ m) : (μ.blocks.take t).sum ≤ t * m := by
  calc
    (μ.blocks.take t).sum ≤ (μ.blocks.take t).length * m := by
      simpa using List.sum_le_length_nsmul (μ.blocks.take t) m
        (fun x hx => h x (List.mem_of_mem_take hx))
    _ ≤ t * m := Nat.mul_le_mul_right m (by simp)

/-- The final observation in §2.2 about rectangular partitions. -/
theorem rectangular_dominates_iff (m r : ℕ) (hm : 0 < m) (μ : Composition (r * m)) :
    Dominates (rectangular m r hm) μ ↔ ∀ x ∈ μ.blocks, x ≤ m := by
  constructor
  · intro h x hx
    have hx' : x ∈ (sorted μ).blocks := (mem_sorted_blocks μ x).mpr hx
    have hp := (ordered_isPartition (partitionOf μ)).pairwise
    change (sorted μ).blocks.Pairwise (· ≥ ·) at hp
    have hh := h 1
    rw [sorted_eq (rectangular_isPartition m r hm)] at hh
    cases hb : (sorted μ).blocks with
    | nil => simp [hb] at hx'
    | cons a as =>
      have ha : a ≤ m := by
        have hrect : ((rectangular m r hm).blocks.take 1).sum ≤ m := by
          cases r <;> simp [rectangular]
        simpa [hb] using hh.trans hrect
      rw [hb] at hp hx'
      rcases List.mem_cons.mp hx' with rfl | hx'
      · exact ha
      · exact (List.pairwise_cons.mp hp).1 x hx' |>.trans ha
  · intro h t
    rw [sorted_eq (rectangular_isPartition m r hm)]
    change ((sorted μ).blocks.take t).sum ≤ (List.take t (List.replicate r m)).sum
    rw [List.take_replicate, List.sum_replicate, smul_eq_mul]
    by_cases ht : t ≤ r
    · rw [min_eq_left ht]
      exact take_sum_le_mul (sorted μ) m t (fun x hx => h x ((mem_sorted_blocks μ x).mp hx))
    · rw [min_eq_right (Nat.le_of_not_ge ht)]
      exact take_sum_le_total (sorted μ) t

/-- Every composition is dominated by the one-part composition. -/
theorem single_dominates (μ : Composition n) (hn : 0 < n) :
    Dominates (Composition.single n hn) μ := by
  intro t
  rw [sorted_eq (show IsPartition (Composition.single n hn) by
    apply List.Pairwise.sortedGE
    simp)]
  cases t with
  | zero => simp
  | succ t => simpa using take_sum_le_total (sorted μ) (t + 1)

/-- Every composition dominates the composition of ones. -/
theorem dominates_ones (μ : Composition n) : Dominates μ (Composition.ones n) := by
  intro t
  rw [sorted_eq (show IsPartition (Composition.ones n) by
    apply List.Pairwise.sortedGE
    simp)]
  simp only [Composition.ones_blocks, List.take_replicate, List.sum_replicate, smul_eq_mul,
    mul_one]
  by_cases ht : (sorted μ).blocks.length ≤ t
  · rw [List.take_of_length_le ht, (sorted μ).blocks_sum]
    exact min_le_right _ _
  · have hlen : (List.take t (sorted μ).blocks).length = t := by simp; omega
    have hp := List.length_nsmul_le_sum ((sorted μ).blocks.take t) 1
      (fun x hx => (sorted μ).blocks_pos (List.mem_of_mem_take hx))
    simp only [smul_eq_mul, mul_one, hlen] at hp
    exact (min_le_left _ _).trans hp

end FiniteGeneralLinear
