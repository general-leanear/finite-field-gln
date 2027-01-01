module

public import FiniteGeneralLinear.Core.Dominance

/-! # Dominance for rectangles in an arbitrary ambient degree

The list-of-parts formulation avoids degree casts when a rectangular
partition is the associated partition of one factor in a parabolic product.

## References

- Carmon2023, §2.2, Definition 2.12 and the rectangular-partition
criterion following it.
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {n : ℕ}

theorem dominates_iff_of_replicate_blocks (μ ν : Composition n) (a c : ℕ) (ha : 0 < a)
    (hμ : μ.blocks = List.replicate c a) :
    Dominates μ ν ↔ ∀ x ∈ ν.blocks, x ≤ a := by
  have hn : n = c * a := by
    simpa only [hμ, List.sum_replicate, smul_eq_mul] using μ.blocks_sum.symm
  subst n
  have he : μ = rectangular a c ha := Composition.ext hμ
  rw [he]
  exact rectangular_dominates_iff a c ha ν

theorem dominates_iff_blocksFun_le_of_replicate (μ ν : Composition n) (a c : ℕ)
    (ha : 0 < a) (hμ : μ.blocks = List.replicate c a) :
    Dominates μ ν ↔ ∀ j, ν.blocksFun j ≤ a := by
  rw [dominates_iff_of_replicate_blocks μ ν a c ha hμ]
  constructor
  · intro h j
    exact h _ (ν.blocksFun_mem_blocks j)
  · intro h x hx
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hx
    exact h j

end FiniteGeneralLinear
