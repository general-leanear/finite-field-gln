module

public import FiniteGeneralLinear.Core.CompositionBoundaries

/-! # Compositions from the zero and one coefficients of the simple roots

## References

- Related composition-boundary encoding: Carmon2023, §2.2,
Definition 2.9, and §2.3, Definition
  2.16.
-/

@[expose] public section

namespace FiniteGeneralLinear

/-- Embed an internal cut position as a boundary between consecutive coordinates. -/
def maskBoundaryEmbedding (n : ℕ) : Fin n ↪ Fin (n + 2) where
  toFun i := i.succ.castSucc
  inj' _ _ h := Fin.succ_inj.mp (Fin.castSucc_inj.mp h)

/-- Boundary set with a cut at each false entry of the mask, including both endpoints. -/
def maskBoundaries {n : ℕ} (b : Fin n → Bool) : CompositionAsSet (n + 1) where
  boundaries := insert 0 (insert (Fin.last (n + 1))
    ((Finset.univ.filter (fun i => b i = false)).map (maskBoundaryEmbedding n)))
  zero_mem := Finset.mem_insert_self _ _
  getLast_mem := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

/-- Composition whose blocks join consecutive coordinates across the true entries of the mask. -/
def compositionFromMask {n : ℕ} (b : Fin n → Bool) : Composition (n + 1) :=
  (maskBoundaries b).toComposition

theorem compositionFromMask_boundary {n : ℕ} (b : Fin n → Bool) (i : Fin n) :
    i.succ.castSucc ∈ (compositionFromMask b).boundaries ↔ b i = false := by
  rw [compositionFromMask, CompositionAsSet.toComposition_boundaries]
  change i.succ.castSucc ∈ insert 0 (insert (Fin.last (n + 1))
    ((Finset.univ.filter (fun j => b j = false)).map (maskBoundaryEmbedding n))) ↔ _
  have h₀ : i.succ.castSucc ≠ (0 : Fin (n + 2)) := by
    intro h
    have hh := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero] at hh
    omega
  have hlast : i.succ.castSucc ≠ Fin.last (n + 1) := by
    intro h
    have hh := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last] at hh
    have hi := i.isLt
    omega
  rw [Finset.mem_insert, Finset.mem_insert]
  simp only [h₀, hlast, false_or]
  change maskBoundaryEmbedding n i ∈
    (Finset.univ.filter (fun j => b j = false)).map (maskBoundaryEmbedding n) ↔ _
  rw [Finset.mem_map']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem compositionFromMask_index_adjacent {n : ℕ} (b : Fin n → Bool) (i : Fin n) :
    (compositionFromMask b).index i.castSucc = (compositionFromMask b).index i.succ ↔
      b i = true := by
  rw [composition_index_adjacent_eq_iff, compositionFromMask_boundary]
  cases b i <;> simp

end FiniteGeneralLinear
