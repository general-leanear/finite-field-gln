module

public import FiniteGeneralLinear.ParabolicInduction.Bruhat.BinaryMargins

/-!
# Two-by-two switches and the zero-one matrix counting theorem

A checkerboard switch preserves both margins. If a zero-one matrix with
decreasing row margins admits no switch, its columns are initial segments.

## References

- Carmon2023, Definitions 3.6–3.7, Theorem 3.8, Lemma 3.11 and
Theorem 3.12 (parameter matrices
  and Bruhat representatives); Math738Lectures, Chapter 4, section on parabolic induction.
-/

@[expose] public section

namespace FiniteGeneralLinear.ParameterMatrix

open scoped BigOperators
open Finset

variable {n : ℕ} {μ ν : Composition n}

/-- Switching a checkerboard produces a different zero-one parameter matrix. -/
theorem exists_ne_zeroOne_of_switch (A : ParameterMatrix μ ν) (hA : A.IsZeroOne)
    (i k : Fin μ.length) (j l : Fin ν.length)
    (hij : A i j = 0) (hkj : A k j = 1) (hil : A i l = 1) (hkl : A k l = 0) :
    ∃ B : ParameterMatrix μ ν, B.IsZeroOne ∧ B ≠ A := by
  have hik : i ≠ k := by intro h; subst k; omega
  have hjl : j ≠ l := by intro h; subst l; omega
  let b := fun x y => if y = j ∨ y = l then A (Equiv.swap i k x) y else A x y
  have hb (x y) : b x y =
      if x = i ∨ x = k then A x (Equiv.swap j l y) else A x y := by
    by_cases hxi : x = i <;> by_cases hxk : x = k <;>
      by_cases hyj : y = j <;> by_cases hyl : y = l <;>
      simp_all [b, Equiv.swap_apply_of_ne_of_ne]
  let B : ParameterMatrix μ ν :=
    { entries := b
      row_sum x := by
        simp_rw [hb]
        by_cases hx : x = i ∨ x = k
        · simp only [hx, ite_true]
          rw [Equiv.sum_comp]
          exact A.row_sum x
        · simpa only [hx, ite_false] using A.row_sum x
      col_sum y := by
        by_cases hy : y = j ∨ y = l
        · simp only [b, hy, ite_true]
          rw [Equiv.sum_comp (Equiv.swap i k) (fun x => A x y)]
          exact A.col_sum y
        · simpa only [b, hy, ite_false] using A.col_sum y }
  refine ⟨B, ?_, ?_⟩
  · intro x y
    change b x y ≤ 1
    dsimp [b]
    split_ifs <;> exact hA _ _
  · intro h
    have he := congrArg (fun M : ParameterMatrix μ ν => M i j) h
    change b i j = A i j at he
    simp [b, hij, hkj] at he

/-- A unique zero-one matrix with decreasing row margins has Ferrers columns. -/
theorem IsZeroOne.isFerrers_of_unique {A : ParameterMatrix μ ν} (hA : A.IsZeroOne)
    (hμ : IsPartition μ)
    (hunique : ∀ B : ParameterMatrix μ ν, B.IsZeroOne → B = A) : A.IsFerrers := by
  have hmono (j : Fin ν.length) : Antitone (fun i => A i j) := by
    intro i k hik
    by_contra hle
    change ¬ A k j ≤ A i j at hle
    have hij : A i j = 0 := by have := hA i j; have := hA k j; omega
    have hkj : A k j = 1 := by have := hA i j; have := hA k j; omega
    have hex : ∃ l, A i l = 1 ∧ A k l = 0 := by
      by_contra! hn
      have hall (l) : A i l ≤ A k l := by
        have h₁ := hA i l
        have h₂ := hA k l
        have h₃ := hn l
        omega
      have hs : (∑ l, A i l) < ∑ l, A k l :=
        sum_lt_sum (fun l _ => hall l) ⟨j, mem_univ j, by omega⟩
      rw [A.row_sum, A.row_sum] at hs
      have hm := hμ.antitone_get hik
      change μ.blocksFun k ≤ μ.blocksFun i at hm
      omega
    obtain ⟨l, hil, hkl⟩ := hex
    obtain ⟨B, hB, hne⟩ := exists_ne_zeroOne_of_switch A hA i k j l hij hkj hil hkl
    exact hne (hunique B hB)
  intro i j
  by_cases hzero : A i j = 0
  · have hs : ν.blocksFun j ≤ i.val := by
      calc
        ν.blocksFun j = ∑ k, A k j := (A.col_sum j).symm
        _ ≤ ∑ k : Fin μ.length, if k.val < i.val then 1 else 0 := by
          apply sum_le_sum
          intro k _
          split_ifs with hki
          · exact hA k j
          · have ht := hmono j (show i ≤ k from Nat.le_of_not_gt hki)
            change A k j ≤ A i j at ht
            omega
        _ = min μ.length i.val := sum_fin_indicator_lt _ _
        _ ≤ i.val := min_le_right _ _
    simp [hzero, Nat.not_lt.mpr hs]
  · have hone : A i j = 1 := by have := hA i j; omega
    have hs : i.val < ν.blocksFun j := by
      have ht : (∑ k : Fin μ.length, if k.val < i.val + 1 then 1 else 0) ≤
          ∑ k, A k j := by
        apply sum_le_sum
        intro k _
        split_ifs with hki
        · have ht := hmono j (show k ≤ i by exact Nat.le_of_lt_succ hki)
          change A i j ≤ A k j at ht
          omega
        · exact Nat.zero_le _
      rw [sum_fin_indicator_lt, A.col_sum, min_eq_right i.isLt] at ht
      omega
    simp [hone, hs]

/-- Ferrers columns force conjugate margins. -/
theorem IsFerrers.eq_conjugate {A : ParameterMatrix μ ν} (hA : A.IsFerrers)
    (hμ : IsPartition μ) (hν : IsPartition ν) : μ = conjugate ν := by
  have hp (r : ℕ) : (μ.blocks.take r).sum = ((conjugate ν).blocks.take r).sum := by
    rw [take_sum_eq_sum_blocksFun, ← sum_min_eq_conjugate_take hν]
    simp_rw [← A.row_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [hA.column_prefix]
    have := hA.column_le_length j
    omega
  apply Dominates.antisymm hμ (conjugate_isPartition ν)
  · intro r
    simp only [sorted_eq hμ, sorted_eq (conjugate_isPartition ν), hp]
    exact le_rfl
  · intro r
    simp only [sorted_eq hμ, sorted_eq (conjugate_isPartition ν), hp]
    exact le_rfl

/-- The unique case of Theorem 3.8, for partitions. -/
theorem card_zeroOne_eq_one_iff (hμ : IsPartition μ) (hν : IsPartition ν) :
    Fintype.card {A : ParameterMatrix μ ν // A.IsZeroOne} = 1 ↔ μ = conjugate ν := by
  constructor
  · intro hcard
    obtain ⟨A, hA⟩ := Fintype.card_eq_one_iff.mp hcard
    apply (A.property.isFerrers_of_unique hμ ?_).eq_conjugate hμ hν
    intro B hB
    exact congrArg Subtype.val (hA ⟨B, hB⟩)
  · intro he
    have hc : ν = conjugate μ := by rw [he, conjugate_involutive hν]
    subst ν
    exact card_zeroOne_conjugate hμ

/-- The zero case of Theorem 3.8, including the converse. -/
theorem card_zeroOne_eq_zero_iff (hμ : IsPartition μ) (hν : IsPartition ν) :
    Fintype.card {A : ParameterMatrix μ ν // A.IsZeroOne} = 0 ↔
      ¬ Dominates (conjugate ν) μ := by
  constructor
  · intro hz hd
    obtain ⟨A, hA⟩ := exists_zeroOne_of_dominates hμ hν hd
    have : Nonempty {A : ParameterMatrix μ ν // A.IsZeroOne} := ⟨⟨A, hA⟩⟩
    have hp := Fintype.card_pos_iff.mpr this
    omega
  · exact card_zeroOne_eq_zero_of_not_dominates hμ hν

/-- The strict case of Theorem 3.8, for partitions. -/
theorem one_lt_card_zeroOne_iff (hμ : IsPartition μ) (hν : IsPartition ν) :
    1 < Fintype.card {A : ParameterMatrix μ ν // A.IsZeroOne} ↔
      Dominates (conjugate ν) μ ∧ μ ≠ conjugate ν := by
  have hz := card_zeroOne_eq_zero_iff hμ hν
  have ho := card_zeroOne_eq_one_iff hμ hν
  constructor
  · intro hc
    constructor
    · by_contra hn
      have := hz.mpr hn
      omega
    · intro he
      have := ho.mpr he
      omega
  · rintro ⟨hd, hn⟩
    have hne0 : Fintype.card {A : ParameterMatrix μ ν // A.IsZeroOne} ≠ 0 :=
      fun h => hz.mp h hd
    have hne1 : Fintype.card {A : ParameterMatrix μ ν // A.IsZeroOne} ≠ 1 :=
      fun h => hn (ho.mp h)
    omega

end FiniteGeneralLinear.ParameterMatrix
