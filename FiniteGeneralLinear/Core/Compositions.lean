module

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Tactic

/-!
# Compositions, conjugation, and dominance (§2.2)

Definition 2.9 uses mathlib's `Composition n`. Unordered partitions use
`Nat.Partition n`; their canonical ordered representatives are decreasing.

## References

- Carmon2023, §2.2, Definitions 2.9–2.12 (compositions, partitions,
conjugation, and dominance).
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {n : ℕ}

/-- Forget the order of the parts of a composition. -/
def partitionOf (μ : Composition n) : Nat.Partition n where
  parts := μ.blocks
  parts_pos := by intro i hi; exact μ.blocks_pos hi
  parts_sum := μ.blocks_sum

/-- Write a partition as a decreasing composition. -/
def ordered (μ : Nat.Partition n) : Composition n where
  blocks := μ.parts.sort (· ≥ ·)
  blocks_pos := by intro i hi; exact μ.parts_pos (by simpa using hi)
  blocks_sum := by rw [← Multiset.sum_coe, Multiset.sort_eq]; exact μ.parts_sum

@[simp]
theorem partitionOf_ordered (μ : Nat.Partition n) : partitionOf (ordered μ) = μ := by
  ext
  simp [partitionOf, ordered]

/-- The decreasing rearrangement of a composition. -/
def sorted (μ : Composition n) : Composition n := ordered (partitionOf μ)

/-- Definition 2.9: a composition is a partition when its parts decrease. -/
def IsPartition (μ : Composition n) : Prop := μ.blocks.SortedGE

instance (μ : Composition n) : Decidable (IsPartition μ) :=
  inferInstanceAs (Decidable μ.blocks.SortedGE)

theorem ordered_isPartition (μ : Nat.Partition n) : IsPartition (ordered μ) :=
  (Multiset.pairwise_sort μ.parts (· ≥ ·)).sortedGE

theorem sorted_eq {μ : Composition n} (hμ : IsPartition μ) : sorted μ = μ := by
  apply Composition.ext
  exact List.mergeSort_eq_self (· ≥ ·) hμ.pairwise

@[simp]
theorem sorted_sorted (μ : Composition n) : sorted (sorted μ) = sorted μ := by
  simp [sorted]

/-- Definition 2.10: conjugation by transposing the Young diagram. -/
def conjugate (μ : Composition n) : Composition n :=
  ordered (partitionOf μ).conjugate

theorem conjugate_isPartition (μ : Composition n) : IsPartition (conjugate μ) :=
  ordered_isPartition _

/-- The parts of the conjugate are the column lengths of the Young diagram. -/
theorem conjugate_blocks (μ : Composition n) :
    (conjugate μ).blocks = (YoungDiagram.ofPartition (partitionOf μ)).transpose.rowLens :=
  List.mergeSort_eq_self _ (YoungDiagram.rowLens_sorted _).pairwise

/-- Double conjugation sorts the parts, as asserted after Definition 2.10. -/
@[simp]
theorem conjugate_conjugate (μ : Composition n) : conjugate (conjugate μ) = sorted μ := by
  simp [conjugate, sorted]

theorem conjugate_involutive {μ : Composition n} (hμ : IsPartition μ) :
    conjugate (conjugate μ) = μ := by rw [conjugate_conjugate, sorted_eq hμ]

/-- Definitions 2.11–2.12: dominance, extended to compositions by sorting their parts.
The larger composition is the first argument. -/
def Dominates (μ ν : Composition n) : Prop :=
  ∀ t : ℕ, ((sorted ν).blocks.take t).sum ≤ ((sorted μ).blocks.take t).sum

@[refl]
theorem Dominates.refl (μ : Composition n) : Dominates μ μ := fun _ => le_rfl

@[trans]
theorem Dominates.trans {μ ν ξ : Composition n} (h : Dominates μ ν)
    (h' : Dominates ν ξ) : Dominates μ ξ := fun t => (h' t).trans (h t)

private theorem eq_of_take_sum_eq {a b : List ℕ}
    (ha : ∀ x ∈ a, 0 < x) (hb : ∀ x ∈ b, 0 < x)
    (h : ∀ t, (a.take t).sum = (b.take t).sum) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys =>
      have h₁ := h 1
      have hy := hb y (by simp)
      simp at h₁
      omega
  | cons x xs ih =>
    cases b with
    | nil =>
      have h₁ := h 1
      have hx := ha x (by simp)
      simp at h₁
      omega
    | cons y ys =>
      have hxy : x = y := by simpa using h 1
      subst y
      congr 1
      apply ih (fun z hz => ha z (by simp [hz])) (fun z hz => hb z (by simp [hz]))
      intro t
      have ht := h (t + 1)
      simpa using ht

/-- Dominance on compositions is a preorder: antisymmetry holds after rearrangement. -/
theorem Dominates.antisymm_sorted {μ ν : Composition n}
    (h : Dominates μ ν) (h' : Dominates ν μ) : sorted μ = sorted ν := by
  apply Composition.ext
  apply eq_of_take_sum_eq
  · exact fun _ hx => (sorted μ).blocks_pos hx
  · exact fun _ hx => (sorted ν).blocks_pos hx
  · intro t
    exact le_antisymm (h' t) (h t)

theorem Dominates.antisymm {μ ν : Composition n}
    (hμ : IsPartition μ) (hν : IsPartition ν)
    (h : Dominates μ ν) (h' : Dominates ν μ) : μ = ν := by
  simpa [sorted_eq hμ, sorted_eq hν] using h.antisymm_sorted h'

/-- The notation `(m^r)` in the thesis, including zero repetitions. -/
def rectangular (m r : ℕ) (hm : 0 < m) : Composition (r * m) where
  blocks := List.replicate r m
  blocks_pos := by intro i hi; rcases List.mem_replicate.mp hi with ⟨_, rfl⟩; exact hm
  blocks_sum := by simp

end FiniteGeneralLinear
