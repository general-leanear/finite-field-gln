module

public import FiniteGeneralLinear.ParabolicInduction.Bruhat.ParameterMatrices
public import FiniteGeneralLinear.Core.ConjugateCounts

/-!
# Ferrers parameter matrices

The zero-one matrix with conjugate margins, and uniqueness among zero-one
matrices with these margins (the equality case in Theorem 3.8).

## References

- Carmon2023, Definitions 3.6–3.7, Theorem 3.8, Lemma 3.11 and
Theorem 3.12 (parameter matrices
  and Bruhat representatives); Math738Lectures, Chapter 4, section on parabolic induction.
-/

@[expose] public section

namespace FiniteGeneralLinear

open scoped BigOperators

theorem sum_fin_indicator_lt (n m : ℕ) :
    (∑ i : Fin n, if i.val < m then 1 else 0) = min n m := by
  have e : {i : Fin n // i.val < m} ≃ Fin (min n m) :=
    { toFun := fun i => ⟨i.val.val, lt_min i.val.isLt i.property⟩
      invFun := fun i => ⟨⟨i.val, (lt_min_iff.mp i.isLt).1⟩, (lt_min_iff.mp i.isLt).2⟩
      left_inv := by intro i; rfl
      right_inv := by intro i; rfl }
  simpa only [Finset.sum_boole, Nat.cast_id, ← Fintype.card_subtype, Fintype.card_fin]
    using Fintype.card_congr e

namespace ParameterMatrix

variable {n : ℕ} {μ ν : Composition n}

/-- The diagram of a partition as a zero-one parameter matrix. -/
def ferrers (μ : Composition n) (hμ : IsPartition μ) : ParameterMatrix μ (conjugate μ) where
  entries i j := if j.val < μ.blocksFun i then 1 else 0
  row_sum i := by
    rw [sum_fin_indicator_lt, min_eq_right (block_le_conjugate_length hμ i)]
  col_sum j := by
    rw [conjugate_blocksFun_of_partition hμ]
    simp only [columnCount, Fintype.card_subtype, Finset.sum_boole, Nat.cast_id]

@[simp]
theorem ferrers_apply (hμ : IsPartition μ) (i j) :
    ferrers μ hμ i j = if j.val < μ.blocksFun i then 1 else 0 := rfl

theorem ferrers_isZeroOne (hμ : IsPartition μ) : (ferrers μ hμ).IsZeroOne := by
  intro i j
  simp only [ferrers_apply]
  split_ifs <;> omega

/-- Columns of a Ferrers matrix are initial segments of ones. -/
def IsFerrers (A : ParameterMatrix μ ν) : Prop :=
  ∀ i j, A i j = if i.val < ν.blocksFun j then 1 else 0

theorem ferrers_isFerrers (hμ : IsPartition μ) : (ferrers μ hμ).IsFerrers := by
  intro i j
  simp only [ferrers_apply, lt_conjugate_blocksFun_iff hμ]

theorem IsFerrers.column_le_length {B : ParameterMatrix μ ν} (hB : B.IsFerrers)
    (j : Fin ν.length) : ν.blocksFun j ≤ μ.length := by
  have h := B.col_sum j
  simp_rw [show ∀ i j, B i j = if i.val < ν.blocksFun j then 1 else 0 from hB] at h
  rw [sum_fin_indicator_lt] at h
  omega

/-- Prefix sums in a Ferrers column attain the upper bound for zero-one matrices. -/
theorem IsFerrers.column_prefix {B : ParameterMatrix μ ν} (hB : B.IsFerrers) (r : ℕ)
    (j : Fin ν.length) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin μ.length => i.val < r), B i j =
      min (ν.blocksFun j) (min μ.length r) := by
  simp_rw [show ∀ i j, B i j = if i.val < ν.blocksFun j then 1 else 0 from hB]
  rw [Finset.sum_filter]
  have he (i : Fin μ.length) :
      (if i.val < r then if i.val < ν.blocksFun j then 1 else 0 else 0) =
        if i.val < min r (ν.blocksFun j) then 1 else 0 := by
    simp only [lt_min_iff]
    split_ifs <;> simp_all
  simp_rw [he]
  rw [sum_fin_indicator_lt]
  omega

/-- A Ferrers matrix is the only zero-one matrix with its row and column sums. -/
theorem IsFerrers.unique_zeroOne {A B : ParameterMatrix μ ν}
    (hB : B.IsFerrers) (hA : A.IsZeroOne) : A = B := by
  have hp (r : ℕ) (j : Fin ν.length) :
      ∑ i ∈ Finset.univ.filter (fun i : Fin μ.length => i.val < r), A i j =
        ∑ i ∈ Finset.univ.filter (fun i : Fin μ.length => i.val < r), B i j := by
    let s := Finset.univ.filter (fun i : Fin μ.length => i.val < r)
    have hcard : s.card = min μ.length r := by
      simpa only [s, Finset.sum_boole, Nat.cast_id] using sum_fin_indicator_lt μ.length r
    have hle (j : Fin ν.length) : ∑ i ∈ s, A i j ≤ ∑ i ∈ s, B i j := by
      rw [hB.column_prefix, ← hcard]
      apply le_min
      · rw [← A.col_sum j]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ s)
      · calc
          ∑ i ∈ s, A i j ≤ ∑ _i ∈ s, 1 := Finset.sum_le_sum (fun i _ => hA i j)
          _ = s.card := by simp
    have hs : (∑ j, ∑ i ∈ s, A i j) = ∑ j, ∑ i ∈ s, B i j := by
      calc
        (∑ j, ∑ i ∈ s, A i j) = ∑ i ∈ s, ∑ j, A i j := Finset.sum_comm
        _ = ∑ i ∈ s, ∑ j, B i j := by simp_rw [A.row_sum, B.row_sum]
        _ = ∑ j, ∑ i ∈ s, B i j := Finset.sum_comm
    exact (Finset.sum_eq_sum_iff_of_le (fun j _ => hle j)).mp hs j (Finset.mem_univ j)
  ext i j
  have h₀ := hp i.val j
  have h₁ := hp (i.val + 1) j
  have hi : Finset.univ.filter (fun a : Fin μ.length => a.val < i.val + 1) =
      insert i (Finset.univ.filter (fun a : Fin μ.length => a.val < i.val)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hi, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at h₁
  omega

/-- The equality case of Theorem 3.8 for a partition and its conjugate. -/
theorem zeroOne_eq_ferrers (hμ : IsPartition μ)
    (A : ParameterMatrix μ (conjugate μ)) (hA : A.IsZeroOne) : A = ferrers μ hμ :=
  (ferrers_isFerrers hμ).unique_zeroOne hA

theorem card_zeroOne_conjugate (hμ : IsPartition μ) :
    Fintype.card {A : ParameterMatrix μ (conjugate μ) // A.IsZeroOne} = 1 := by
  let : Unique {A : ParameterMatrix μ (conjugate μ) // A.IsZeroOne} :=
    { default := ⟨ferrers μ hμ, ferrers_isZeroOne hμ⟩
      uniq := fun A => Subtype.ext (zeroOne_eq_ferrers hμ A.val A.property) }
  exact Fintype.card_unique

/-- Counting boxes in the first `r` rows of the conjugate by columns. -/
theorem sum_min_eq_conjugate_take (hν : IsPartition ν) (r : ℕ) :
    ∑ j : Fin ν.length, min (ν.blocksFun j) r = ((conjugate ν).blocks.take r).sum := by
  let B := (ferrers ν hν).transpose
  have hB : B.IsFerrers := fun _ _ => rfl
  rw [take_sum_eq_sum_blocksFun]
  simp_rw [← B.row_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [hB.column_prefix]
  have hlen := block_le_conjugate_length hν j
  omega

/-- Necessity in Theorem 3.8, for decreasing row and column margins. -/
theorem IsZeroOne.conjugate_dominates {A : ParameterMatrix μ ν} (hA : A.IsZeroOne)
    (hμ : IsPartition μ) (hν : IsPartition ν) : Dominates (conjugate ν) μ := by
  intro r
  rw [sorted_eq hμ, sorted_eq (conjugate_isPartition ν), take_sum_eq_sum_blocksFun]
  let s := Finset.univ.filter (fun i : Fin μ.length => i.val < r)
  have hcard : s.card ≤ r := by
    have he : s.card = min μ.length r := by
      simpa only [s, Finset.sum_boole, Nat.cast_id] using sum_fin_indicator_lt μ.length r
    rw [he]
    exact min_le_right _ _
  calc
    ∑ i ∈ s, μ.blocksFun i ≤ ∑ j, min (ν.blocksFun j) s.card := hA.rows_sum_le s
    _ ≤ ∑ j, min (ν.blocksFun j) r :=
      Finset.sum_le_sum (fun j _ => min_le_min_left _ hcard)
    _ = _ := sum_min_eq_conjugate_take hν r

/-- The zero case of Theorem 3.8, for partitions. -/
theorem card_zeroOne_eq_zero_of_not_dominates (hμ : IsPartition μ) (hν : IsPartition ν)
    (h : ¬ Dominates (conjugate ν) μ) :
    Fintype.card {A : ParameterMatrix μ ν // A.IsZeroOne} = 0 := by
  let : IsEmpty {A : ParameterMatrix μ ν // A.IsZeroOne} :=
    ⟨fun A => h (A.property.conjugate_dominates hμ hν)⟩
  exact Fintype.card_of_isEmpty

end ParameterMatrix

end FiniteGeneralLinear
