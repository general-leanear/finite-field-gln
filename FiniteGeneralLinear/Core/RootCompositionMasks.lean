module

public import FiniteGeneralLinear.Core.CompositionMasks

/-! # Simple-root masks in an arbitrary ambient degree

The adjacent-pair formulation also covers degree zero and avoids casts
when the ambient degree is a product. A run of one coefficients belongs
to a single composition block, with the expected lower bound on its size.

## References

- Related root-boundary encoding: Carmon2023, §2.2, Definition 2.9,
and §2.3, Definition 2.16
  (parabolics indexed by compositions).
-/

@[expose] public section

namespace FiniteGeneralLinear

/-- Ordered pairs of adjacent coordinates, indexing the simple roots in dimension `n`. -/
abbrev AdjacentPositions (n : ℕ) := {p : Fin n × Fin n // p.1.val + 1 = p.2.val}

theorem composition_index_adjacent_eq_iff_general {n : ℕ}
    (μ : Composition n) (i j : Fin n) (hij : i.val + 1 = j.val) :
    μ.index i = μ.index j ↔ j.castSucc ∉ μ.boundaries := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hi : i.val < n := by have hj := j.isLt; omega
    let q : Fin n := ⟨i.val, hi⟩
    have hq : q.castSucc = i := Fin.ext rfl
    have hq' : q.succ = j := Fin.ext hij
    simpa only [hq, hq'] using composition_index_adjacent_eq_iff μ q

/-- Regard the second coordinate of a simple root as an internal composition boundary. -/
def rootBoundaryEmbedding (n : ℕ) : AdjacentPositions n ↪ Fin (n + 1) where
  toFun p := p.val.2.castSucc
  inj' p q he := by
    have h₂ := Fin.castSucc_inj.mp he
    have h₁ : p.val.1 = q.val.1 := by
      apply Fin.ext
      have hh := congrArg Fin.val h₂
      have hp := p.property
      have hq := q.property
      omega
    exact Subtype.ext (Prod.ext h₁ h₂)

/-- Composition boundaries at the false simple roots of the mask, together with both endpoints. -/
def rootMaskBoundaries {n : ℕ} (b : AdjacentPositions n → Bool) : CompositionAsSet n where
  boundaries := insert 0 (insert (Fin.last n)
    ((Finset.univ.filter (fun p => b p = false)).map (rootBoundaryEmbedding n)))
  zero_mem := Finset.mem_insert_self _ _
  getLast_mem := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

/-- Composition obtained by cutting between adjacent coordinates exactly where the root mask is
false. -/
def compositionFromRootMask {n : ℕ} (b : AdjacentPositions n → Bool) : Composition n :=
  (rootMaskBoundaries b).toComposition

theorem compositionFromRootMask_boundary {n : ℕ} (b : AdjacentPositions n → Bool)
    (p : AdjacentPositions n) :
    p.val.2.castSucc ∈ (compositionFromRootMask b).boundaries ↔ b p = false := by
  rw [compositionFromRootMask, CompositionAsSet.toComposition_boundaries]
  change p.val.2.castSucc ∈ insert 0 (insert (Fin.last n)
    ((Finset.univ.filter (fun q => b q = false)).map (rootBoundaryEmbedding n))) ↔ _
  have h₀ : p.val.2.castSucc ≠ (0 : Fin (n + 1)) := by
    intro he
    have hh := congrArg Fin.val he
    have hp := p.property
    simp only [Fin.val_castSucc, Fin.val_zero] at hh
    omega
  have hlast : p.val.2.castSucc ≠ Fin.last n := by
    intro he
    have hh := congrArg Fin.val he
    have hp := p.val.2.isLt
    simp only [Fin.val_castSucc, Fin.val_last] at hh
    omega
  rw [Finset.mem_insert, Finset.mem_insert]
  simp only [h₀, hlast, false_or]
  change rootBoundaryEmbedding n p ∈
    (Finset.univ.filter (fun q => b q = false)).map (rootBoundaryEmbedding n) ↔ _
  rw [Finset.mem_map']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem compositionFromRootMask_index_adjacent {n : ℕ}
    (b : AdjacentPositions n → Bool) (p : AdjacentPositions n) :
    (compositionFromRootMask b).index p.val.1 =
      (compositionFromRootMask b).index p.val.2 ↔ b p = true := by
  rw [composition_index_adjacent_eq_iff_general _ _ _ p.property,
    compositionFromRootMask_boundary]
  cases b p <;> simp

theorem composition_index_eq_of_no_boundary {n : ℕ} (μ : Composition n)
    (x y : Fin n) (hxy : x ≤ y)
    (hB : ∀ z : Fin (n + 1), x.val < z.val → z.val ≤ y.val → z ∉ μ.boundaries) :
    μ.index x = μ.index y := by
  by_contra he
  have hle := composition_index_monotone μ hxy
  have hlt : (μ.index x).val + 1 ≤ (μ.index y).val := by
    have hn : (μ.index x).val ≠ (μ.index y).val := fun h => he (Fin.ext h)
    omega
  let z := μ.boundary (μ.index x).succ
  have hx : x.val < z.val := μ.lt_sizeUpTo_index_succ x
  have hy : z.val ≤ y.val :=
    (μ.monotone_sizeUpTo hlt).trans (μ.sizeUpTo_index_le y)
  apply hB z hx hy
  exact Finset.mem_map.mpr ⟨(μ.index x).succ, Finset.mem_univ _, rfl⟩

theorem compositionFromRootMask_index_eq {n : ℕ} (b : AdjacentPositions n → Bool)
    (x y : Fin n) (hxy : x ≤ y)
    (hb : ∀ p : AdjacentPositions n, x.val ≤ p.val.1.val → p.val.2.val ≤ y.val → b p = true) :
    (compositionFromRootMask b).index x = (compositionFromRootMask b).index y := by
  apply composition_index_eq_of_no_boundary _ x y hxy
  intro z hx hy hz
  have hzpos : 0 < z.val := lt_of_le_of_lt (Nat.zero_le x.val) hx
  let j : Fin n := ⟨z.val, lt_of_le_of_lt hy y.isLt⟩
  let i : Fin n := ⟨z.val - 1, by have := y.isLt; omega⟩
  let p : AdjacentPositions n := ⟨(i, j), by change z.val - 1 + 1 = z.val; omega⟩
  have hp : b p = true := hb p (by change x.val ≤ z.val - 1; omega) hy
  have hfalse : b p = false := (compositionFromRootMask_boundary b p).mp hz
  rw [hp] at hfalse
  cases hfalse

theorem compositionFromRootMask_block_large {n : ℕ} (b : AdjacentPositions n → Bool)
    (x y : Fin n) (hxy : x ≤ y)
    (hb : ∀ p : AdjacentPositions n, x.val ≤ p.val.1.val → p.val.2.val ≤ y.val → b p = true) :
    y.val - x.val + 1 ≤ (compositionFromRootMask b).blocksFun
      ((compositionFromRootMask b).index x) :=
  composition_block_large_of_same_index _ x y (compositionFromRootMask_index_eq b x y hxy hb) hxy

end FiniteGeneralLinear
