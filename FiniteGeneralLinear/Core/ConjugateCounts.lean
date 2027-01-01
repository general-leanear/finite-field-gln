module

public import FiniteGeneralLinear.Core.Dominance

/-!
# Conjugation as counting columns

Connect the Young-diagram definition of conjugation with Definition 2.10's
formula counting the parts strictly greater than a given zero-based column.

## References

- Carmon2023, §2.2, Definition 2.10 (the column-count formula for
conjugate partitions).
-/

@[expose] public section

namespace FiniteGeneralLinear

open scoped BigOperators

/-- The number of parts extending into column `j`. -/
def columnCount {n : ℕ} (μ : Composition n) (j : ℕ) : ℕ :=
  Fintype.card {i : Fin μ.length // j < μ.blocksFun i}

/-- Prefix sums can be computed using the block-index function. -/
theorem take_sum_eq_sum_blocksFun {n : ℕ} (μ : Composition n) (r : ℕ) :
    (μ.blocks.take r).sum =
      ∑ i ∈ Finset.univ.filter (fun i : Fin μ.length => i.val < r), μ.blocksFun i := by
  induction r with
  | zero => simp
  | succ r ih =>
    by_cases hr : r < μ.length
    · have hs : Finset.univ.filter (fun i : Fin μ.length => i.val < r + 1) =
          insert ⟨r, hr⟩ (Finset.univ.filter (fun i : Fin μ.length => i.val < r)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hs, Finset.sum_insert (by simp), ← ih]
      rw [List.sum_take_succ _ _ hr]
      simp [Composition.blocksFun, add_comm]
    · have hlen : μ.blocks.length ≤ r := Nat.le_of_not_gt hr
      rw [List.take_of_length_le (hlen.trans (Nat.le_succ r)), μ.blocks_sum]
      have hs : Finset.univ.filter (fun i : Fin μ.length => i.val < r + 1) = Finset.univ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        omega
      rw [hs, μ.sum_blocksFun]

/-- A column has one cell for each row whose length exceeds its column index. -/
private theorem colLen_ofRowLens (w : List ℕ) (hw : w.SortedGE) (j : ℕ) :
    (YoungDiagram.ofRowLens w hw).colLen j =
      Fintype.card {i : Fin w.length // j < w[i]} := by
  classical
  rw [YoungDiagram.colLen_eq_card, Fintype.card_subtype]
  symm
  apply Finset.card_bij (fun i _ => (i.val, j))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact YoungDiagram.mem_col_iff.mpr
      ⟨YoungDiagram.mem_ofRowLens.mpr ⟨i.isLt, hi⟩, rfl⟩
  · intro i _ i' _ h
    exact Fin.ext (congrArg Prod.fst h)
  · intro c hc
    obtain ⟨hc, hj⟩ := YoungDiagram.mem_col_iff.mp hc
    obtain ⟨hi, hij⟩ := YoungDiagram.mem_ofRowLens.mp hc
    refine ⟨⟨c.1, hi⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change j < w[c.1]
      simpa only [hj] using hij
    · exact Prod.ext rfl hj.symm

/-- Definition 2.10's counting formula for the parts of the conjugate. -/
theorem conjugate_blocksFun {n : ℕ} (μ : Composition n) (j : Fin (conjugate μ).length) :
    (conjugate μ).blocksFun j = columnCount (sorted μ) j := by
  change (conjugate μ).blocks[j.val] = _
  simp only [conjugate_blocks, YoungDiagram.get_rowLens, YoungDiagram.rowLen_transpose]
  exact colLen_ofRowLens _ _ _

/-- For an already decreasing composition, no rearrangement is needed in the count. -/
theorem conjugate_blocksFun_of_partition {n : ℕ} {μ : Composition n}
    (hμ : IsPartition μ) (j : Fin (conjugate μ).length) :
    (conjugate μ).blocksFun j = columnCount μ j := by
  rw [conjugate_blocksFun, sorted_eq hμ]

/-- A box belongs to a row exactly when it belongs to the corresponding column. -/
theorem lt_conjugate_blocksFun_iff {n : ℕ} {μ : Composition n} (hμ : IsPartition μ)
    (i : Fin μ.length) (j : Fin (conjugate μ).length) :
    i.val < (conjugate μ).blocksFun j ↔ j.val < μ.blocksFun i := by
  change μ.blocks.SortedGE at hμ
  rw [conjugate_blocksFun_of_partition hμ]
  have hc : columnCount μ j = (YoungDiagram.ofRowLens μ.blocks hμ).colLen j :=
    (colLen_ofRowLens μ.blocks hμ j).symm
  rw [hc, ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_ofRowLens]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨i.isLt, h⟩⟩

/-- The conjugate has enough columns to contain every row of a partition. -/
theorem block_le_conjugate_length {n : ℕ} {μ : Composition n} (hμ : IsPartition μ)
    (i : Fin μ.length) : μ.blocksFun i ≤ (conjugate μ).length := by
  have he : YoungDiagram.ofPartition (partitionOf μ) = YoungDiagram.ofRowLens μ.blocks hμ := by
    unfold YoungDiagram.ofPartition
    congr 1
    exact congrArg Composition.blocks (sorted_eq hμ)
  have hl : (conjugate μ).length = (YoungDiagram.ofRowLens μ.blocks hμ).rowLen 0 := by
    change (conjugate μ).blocks.length = _
    rw [conjugate_blocks, YoungDiagram.length_rowLens, YoungDiagram.colLen_transpose, he]
  rw [hl]
  have h := (YoungDiagram.ofRowLens μ.blocks hμ).rowLen_anti 0 i (Nat.zero_le _)
  change (YoungDiagram.ofRowLens μ.blocks hμ).rowLen
    (⟨i.val, i.isLt⟩ : Fin μ.blocks.length) ≤ _ at h
  rw [YoungDiagram.rowLen_ofRowLens (hw := hμ) (⟨i.val, i.isLt⟩ : Fin μ.blocks.length)] at h
  exact h

end FiniteGeneralLinear
