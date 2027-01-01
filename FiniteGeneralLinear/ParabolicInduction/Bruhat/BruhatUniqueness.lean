module

public import FiniteGeneralLinear.ParabolicInduction.Bruhat.BruhatElimination
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rank invariants of parabolic double cosets

Southwest block rectangles have ranks invariant under the two parabolics.
For a permutation matrix these ranks count its ones in the rectangle, and
recover every entry of its parameter matrix by taking successive differences.

## References

- Carmon2023, Lemma 3.11 and Theorems 3.12 and 3.15 (Bruhat
decomposition and parabolic double
  cosets); Math738Lectures, Chapter 4, section on parabolic induction.
-/

@[expose] public section

namespace FiniteGeneralLinear

open scoped BigOperators
open Finset Matrix

variable {F : Type*} [Field F] {n : ℕ}

theorem permutationMatrix_apply (w : Equiv.Perm (Fin n)) (i j : Fin n) :
    (permutationMatrix (F := F) w).val i j = if i = w j then 1 else 0 := by
  change w.symm.toPEquiv.toMatrix i j = _
  simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.symm_apply_eq]

namespace Bruhat

/-- Rows from block `a` onward and columns strictly before block `b`. -/
def corner (μ ν : Composition n) (a b : ℕ) (M : Matrix (Fin n) (Fin n) F) :
    Matrix {x : Fin n // a ≤ (μ.index x).val} {y : Fin n // (ν.index y).val < b} F :=
  M.submatrix Subtype.val Subtype.val

theorem corner_mul_left (μ ν : Composition n) (a b : ℕ) (p : parabolic (F := F) μ)
    (M : Matrix (Fin n) (Fin n) F) :
    corner μ ν a b (p.val.val * M) =
      p.val.val.submatrix (fun x : {x : Fin n // a ≤ (μ.index x).val} => x.val) Subtype.val *
        corner μ ν a b M := by
  ext i j
  simp only [corner, Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← Finset.sum_subtype (univ.filter (fun x : Fin n => a ≤ (μ.index x).val))
    (by simp) (fun k => p.val.val i.val k * M k j.val)]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro k _ hk
  have hki : μ.index k < μ.index i.val := by
    have := i.property
    simp only [mem_filter, mem_univ, true_and, not_le] at hk
    change (μ.index k).val < (μ.index i.val).val
    exact lt_of_lt_of_le hk this
  rw [p.property hki, zero_mul]

theorem corner_mul_right (μ ν : Composition n) (a b : ℕ) (q : parabolic (F := F) ν)
    (M : Matrix (Fin n) (Fin n) F) :
    corner μ ν a b (M * q.val.val) = corner μ ν a b M *
      q.val.val.submatrix (fun x : {x : Fin n // (ν.index x).val < b} => x.val) Subtype.val := by
  ext i j
  simp only [corner, Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← Finset.sum_subtype (univ.filter (fun x : Fin n => (ν.index x).val < b))
    (by simp) (fun k => M i.val k * q.val.val k j.val)]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro k _ hk
  have hjk : ν.index j.val < ν.index k := by
    have := j.property
    simp only [mem_filter, mem_univ, true_and, not_lt] at hk
    change (ν.index j.val).val < (ν.index k).val
    exact lt_of_lt_of_le this hk
  rw [q.property hjk, mul_zero]

/-- Multiplication by the parabolics cannot increase any southwest rectangle rank. -/
theorem corner_rank_mul_le (μ ν : Composition n) (a b : ℕ)
    (p : parabolic (F := F) μ) (q : parabolic (F := F) ν) (g : GeneralLinear n F) :
    (corner μ ν a b (p.val * g * q.val).val).rank ≤ (corner μ ν a b g.val).rank := by
  change (corner μ ν a b (p.val.val * g.val * q.val.val)).rank ≤ _
  rw [Matrix.mul_assoc, corner_mul_left, corner_mul_right]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)

/-- Southwest rectangle ranks are invariants of parabolic double cosets. -/
theorem corner_rank_mul (μ ν : Composition n) (a b : ℕ)
    (p : parabolic (F := F) μ) (q : parabolic (F := F) ν) (g : GeneralLinear n F) :
    (corner μ ν a b (p.val * g * q.val).val).rank = (corner μ ν a b g.val).rank := by
  apply le_antisymm (corner_rank_mul_le μ ν a b p q g)
  have h := corner_rank_mul_le μ ν a b p⁻¹ q⁻¹ (p.val * g * q.val)
  have he : (p⁻¹).val * (p.val * g * q.val) * (q⁻¹).val = g := by
    change p.val⁻¹ * (p.val * g * q.val) * q.val⁻¹ = g
    group
  rwa [he] at h

/-- A permutation rectangle has rank equal to the number of ones it contains. -/
theorem corner_rank_permutation (μ ν : Composition n) (a b : ℕ)
    (w : Equiv.Perm (Fin n)) :
    (corner μ ν a b (permutationMatrix (F := F) w).val).rank =
      (univ.filter (fun x : Fin n => a ≤ (μ.index (w x)).val ∧ (ν.index x).val < b)).card := by
  classical
  let T := {x : Fin n // a ≤ (μ.index (w x)).val ∧ (ν.index x).val < b}
  let M := corner μ ν a b (permutationMatrix (F := F) w).val
  let er : T → {x : Fin n // a ≤ (μ.index x).val} := fun x => ⟨w x.val, x.property.1⟩
  let ec : T → {x : Fin n // (ν.index x).val < b} := fun x => ⟨x.val, x.property.2⟩
  have hsub : M.submatrix er ec = (1 : Matrix T T F) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [M, corner, er, ec, permutationMatrix_apply]
    · have hv : i.val ≠ j.val := fun he => h (Subtype.ext he)
      simp [M, corner, er, ec, permutationMatrix_apply, h, hv]
  have hcard : Fintype.card T =
      (univ.filter (fun x : Fin n => a ≤ (μ.index (w x)).val ∧ (ν.index x).val < b)).card := by
    simp [T, Fintype.card_subtype]
  change M.rank = _
  rw [← hcard]
  apply le_antisymm
  · let s : Finset {x : Fin n // a ≤ (μ.index x).val} :=
      univ.filter (fun x => (ν.index (w.symm x.val)).val < b)
    have hz : Function.support M.row ⊆ s := by
      intro i hi
      by_contra hn
      apply hi
      funext j
      have hne : i.val ≠ w j.val := by
        intro he
        have hs : i ∈ s := by simp [s, he, j.property]
        exact hn hs
      simp [M, corner, permutationMatrix_apply, hne]
    have hequiv : T ≃ {x // x ∈ s} :=
      { toFun := fun x => ⟨er x, by simp [s, er, x.property.2]⟩
        invFun := fun x => ⟨w.symm x.val.val, by
          constructor
          · simpa using x.val.property
          · exact (mem_filter.mp x.property).2⟩
        left_inv := by intro x; apply Subtype.ext; simp [er]
        right_inv := by intro x; apply Subtype.ext; apply Subtype.ext; simp [er] }
    have hs : s.card = Fintype.card T := by
      simpa only [Fintype.card_coe] using (Fintype.card_congr hequiv).symm
    exact (Matrix.rank_le_card_of_support_subset M s hz).trans hs.le
  · have h := Matrix.rank_submatrix_le M er ec
    rw [hsub, Matrix.rank_one] at h
    exact h

end Bruhat

/-- Counting entries of `A(w)` over an arbitrary rectangle counts the corresponding
ones of the permutation matrix.
-/
theorem parameterOfPermutation_rectangle (μ ν : Composition n) (w : Equiv.Perm (Fin n))
    (I : Finset (Fin μ.length)) (J : Finset (Fin ν.length)) :
    (∑ i ∈ I, ∑ j ∈ J, parameterOfPermutation μ ν w i j) =
      (univ.filter (fun x : Fin n => μ.index (w x) ∈ I ∧ ν.index x ∈ J)).card := by
  calc
    _ = ∑ i ∈ I, (univ.filter (fun x : Fin n => μ.index (w x) = i ∧ ν.index x ∈ J)).card := by
      apply sum_congr rfl
      intro i _
      have h := sum_card_fiberwise_eq_card_filter
        (univ.filter (fun x : Fin n => μ.index (w x) = i)) J ν.index
      simpa only [parameterOfPermutation, filter_filter] using h
    _ = _ := by
      have h := sum_card_fiberwise_eq_card_filter
        (univ.filter (fun x : Fin n => ν.index x ∈ J)) I (fun x => μ.index (w x))
      simpa only [filter_filter, and_comm] using h

namespace ParameterMatrix

variable {μ ν : Composition n}

/-- The ranks of southwest rectangles of `w_A` are the corresponding sums in `A`. -/
theorem representative_corner_rank (A : ParameterMatrix μ ν) (a b : ℕ) :
    (Bruhat.corner μ ν a b (A.representative (F := F)).val).rank =
      ∑ i ∈ univ.filter (fun i : Fin μ.length => a ≤ i.val),
        ∑ j ∈ univ.filter (fun j : Fin ν.length => j.val < b), A i j := by
  rw [representative, Bruhat.corner_rank_permutation]
  have h := parameterOfPermutation_rectangle μ ν A.permutation
    (univ.filter (fun i : Fin μ.length => a ≤ i.val))
    (univ.filter (fun j : Fin ν.length => j.val < b))
  simpa only [parameterOfPermutation_permutation, mem_filter, mem_univ, true_and] using h.symm

/-- Southwest cumulative sums determine all entries of a parameter matrix. -/
theorem eq_of_rectangle_sums {A B : ParameterMatrix μ ν}
    (h : ∀ a b : ℕ,
      (∑ i ∈ univ.filter (fun i : Fin μ.length => a ≤ i.val),
        ∑ j ∈ univ.filter (fun j : Fin ν.length => j.val < b), A i j) =
      ∑ i ∈ univ.filter (fun i : Fin μ.length => a ≤ i.val),
        ∑ j ∈ univ.filter (fun j : Fin ν.length => j.val < b), B i j) : A = B := by
  have hrow (i : Fin μ.length) (b : ℕ) :
      (∑ j ∈ univ.filter (fun j : Fin ν.length => j.val < b), A i j) =
        ∑ j ∈ univ.filter (fun j : Fin ν.length => j.val < b), B i j := by
    have h₀ := h i.val b
    have h₁ := h (i.val + 1) b
    have hi : univ.filter (fun k : Fin μ.length => i.val ≤ k.val) =
        insert i (univ.filter (fun k : Fin μ.length => i.val + 1 ≤ k.val)) := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    rw [hi, sum_insert (by simp), sum_insert (by simp)] at h₀
    omega
  ext i j
  have h₀ := hrow i j.val
  have h₁ := hrow i (j.val + 1)
  have hj : univ.filter (fun k : Fin ν.length => k.val < j.val + 1) =
      insert j (univ.filter (fun k : Fin ν.length => k.val < j.val)) := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [hj, sum_insert (by simp), sum_insert (by simp)] at h₁
  omega

/-- Uniqueness in Theorem 3.12: distinct parameter matrices give distinct
parabolic double cosets, over every field.
-/
theorem representative_doubleCoset_injective : Function.Injective
    (fun A : ParameterMatrix μ ν => DoubleCoset.mk
      (parabolic (F := F) μ) (parabolic (F := F) ν) A.representative) := by
  intro A B h
  obtain ⟨p, hp, q, hq, he⟩ := DoubleCoset.eq.mp h
  apply eq_of_rectangle_sums
  intro a b
  have hr := Bruhat.corner_rank_mul (F := F) μ ν a b ⟨p, hp⟩ ⟨q, hq⟩ A.representative
  have he' := congrArg (fun g : GeneralLinear n F => (Bruhat.corner μ ν a b g.val).rank) he
  exact (A.representative_corner_rank (F := F) a b).symm.trans
    ((he'.trans hr).symm.trans (B.representative_corner_rank (F := F) a b))

end ParameterMatrix

/-- Theorem 3.12: the canonical representatives biject parameter matrices with
the parabolic double quotient. -/
noncomputable def bruhatEquiv (μ ν : Composition n) :
    ParameterMatrix μ ν ≃ DoubleCoset.Quotient
      (↑(parabolic (F := F) μ) : Set (GeneralLinear n F))
      (↑(parabolic (F := F) ν) : Set (GeneralLinear n F)) :=
  Equiv.ofBijective _ ⟨ParameterMatrix.representative_doubleCoset_injective,
    bruhat_representatives_surjective μ ν⟩

@[simp]
theorem bruhatEquiv_apply (μ ν : Composition n) (A : ParameterMatrix μ ν) :
    bruhatEquiv (F := F) μ ν A =
      DoubleCoset.mk (parabolic μ) (parabolic ν) A.representative := rfl

/-- Each invertible matrix belongs to exactly one canonical Bruhat double coset. -/
theorem existsUnique_bruhat_representative (μ ν : Composition n) (g : GeneralLinear n F) :
    ∃! A : ParameterMatrix μ ν, g ∈ DoubleCoset.doubleCoset A.representative
      (parabolic (F := F) μ) (parabolic (F := F) ν) := by
  obtain ⟨A, hA⟩ := exists_bruhat_representative μ ν g
  refine ⟨A, hA, ?_⟩
  intro B hB
  apply ParameterMatrix.representative_doubleCoset_injective (F := F)
  have heA := DoubleCoset.eq.mpr (DoubleCoset.mem_doubleCoset.mp hA)
  have heB := DoubleCoset.eq.mpr (DoubleCoset.mem_doubleCoset.mp hB)
  exact heB.trans heA.symm

end FiniteGeneralLinear
