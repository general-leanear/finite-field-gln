module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.BlockNormalization

/-! # Parts of a positive block normalization

Deleting zero-sized blocks preserves bounds on the parts. In particular,
normalizing a constant positive block size gives a rectangular composition.

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

namespace FiniteGeneralLinear.BlockDecomposition.Normalization

variable {n : ℕ} {D : BlockDecomposition n} (N : D.Normalization)

theorem size_le_of_blocksFun_le {a : ℕ} (h : ∀ i, N.composition.blocksFun i ≤ a)
    (j : Fin D.length) : D.size j ≤ a := by
  by_cases hj : 0 < D.size j
  · obtain ⟨i, rfl⟩ := N.covers j hj
    rw [← N.size_eq]
    exact h i
  · omega

theorem blocks_eq_replicate_of_constant_size (a : ℕ) (ha : 0 < a)
    (hs : ∀ i, D.size i = a) : N.composition.blocks = List.replicate D.length a := by
  classical
  have hlen : N.composition.length = D.length := by
    rw [N.length_eq]
    have he : D.active = Finset.univ := by
      ext i
      simp only [BlockDecomposition.mem_active, hs, ha, Finset.mem_univ]
    simp [he]
  have hb : N.composition.blocksFun = fun _ => a := by
    funext i
    exact (N.size_eq i).trans (hs (N.label i))
  have hof : List.ofFn N.composition.blocksFun = N.composition.blocks := List.ofFn_get _
  rw [← hof, hb, List.ofFn_const, hlen]

end FiniteGeneralLinear.BlockDecomposition.Normalization
