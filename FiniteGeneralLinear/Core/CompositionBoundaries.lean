module

public import FiniteGeneralLinear.Core.Compositions

/-! # Composition boundaries and adjacent block indices

An adjacent pair belongs to the same block exactly when no composition
boundary separates it. These are the coefficients of the
Zelevinsky
characters in Carmon's Definition 4.11.

## References

- Carmon2023, §4.2, Definition 4.11
(Zelevinsky vectors); Math738Lectures, Chapter 6,
“Whittaker
  vectors and parabolic induction.”
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {n : ℕ}

theorem composition_index_monotone (μ : Composition n) : Monotone μ.index := by
  intro x y hxy
  by_contra h
  have hlt : (μ.index y).val + 1 ≤ (μ.index x).val := by
    have hh := lt_of_not_ge h
    exact hh
  have hm := μ.monotone_sizeUpTo hlt
  have hx := μ.sizeUpTo_index_le x
  have hy := μ.lt_sizeUpTo_index_succ y
  change y.val < μ.sizeUpTo ((μ.index y).val + 1) at hy
  omega

theorem composition_index_adjacent_eq_iff (μ : Composition (n + 1)) (i : Fin n) :
    μ.index i.castSucc = μ.index i.succ ↔ i.succ.castSucc ∉ μ.boundaries := by
  constructor
  · intro he hb
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hb
    have hb' := congrArg Fin.val hb
    change μ.sizeUpTo b.val = i.val + 1 at hb'
    have hx := μ.sizeUpTo_index_le i.castSucc
    have hy := μ.lt_sizeUpTo_index_succ i.succ
    rw [← he] at hy
    change i.val + 1 < μ.sizeUpTo ((μ.index i.castSucc).val + 1) at hy
    by_cases h : b.val ≤ (μ.index i.castSucc).val
    · have hm := μ.monotone_sizeUpTo h
      change μ.sizeUpTo (μ.index i.castSucc).val ≤ i.val at hx
      omega
    · have hm := μ.monotone_sizeUpTo (show (μ.index i.castSucc).val + 1 ≤ b.val by omega)
      omega
  · intro hb
    by_contra he
    have hle := composition_index_monotone μ
      (show i.castSucc ≤ i.succ by change i.val ≤ i.val + 1; omega)
    have hlt : (μ.index i.castSucc).val + 1 ≤ (μ.index i.succ).val := by
      have hn : (μ.index i.castSucc).val ≠ (μ.index i.succ).val := fun h => he (Fin.ext h)
      omega
    have hm := μ.monotone_sizeUpTo hlt
    have hy := μ.sizeUpTo_index_le i.succ
    have hx := μ.lt_sizeUpTo_index_succ i.castSucc
    change i.val < μ.sizeUpTo ((μ.index i.castSucc).val + 1) at hx
    change μ.sizeUpTo (μ.index i.succ).val ≤ i.val + 1 at hy
    have hs : μ.sizeUpTo ((μ.index i.castSucc).val + 1) = i.val + 1 := by omega
    apply hb
    apply Finset.mem_map.mpr
    refine ⟨(μ.index i.castSucc).succ, Finset.mem_univ _, ?_⟩
    exact Fin.ext hs

theorem composition_block_large_of_same_index (μ : Composition n) (x y : Fin n)
    (he : μ.index x = μ.index y) (hxy : x ≤ y) :
    y.val - x.val + 1 ≤ μ.blocksFun (μ.index x) := by
  have hx := μ.sizeUpTo_index_le x
  have hy := μ.lt_sizeUpTo_index_succ y
  rw [← he] at hy
  change y.val < μ.sizeUpTo ((μ.index x).val + 1) at hy
  rw [μ.sizeUpTo_succ' (μ.index x)] at hy
  omega

end FiniteGeneralLinear
