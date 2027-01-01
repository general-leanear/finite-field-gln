module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.TwoBlocks

/-! # The initial general-linear block in standard coordinates

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open BlockDecomposition

variable {F : Type*} [Field F] {a n : ℕ}

/-- Split the first `a` coordinates off from an `n`-dimensional space. -/
def initialCoordinates (h : a ≤ n) : Fin a ⊕ Fin (n - a) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))

@[simp] theorem initialCoordinates_inl_val (h : a ≤ n) (i : Fin a) :
    (initialCoordinates h (.inl i)).val = i.val := rfl

@[simp] theorem initialCoordinates_inr_val (h : a ≤ n) (i : Fin (n - a)) :
    (initialCoordinates h (.inr i)).val = a + i.val := rfl

/-- The homomorphism `g ↦ diag(g,I)` in the first `a` coordinates. -/
def firstBlockEmbedding (h : a ≤ n) : GeneralLinear a F →* GeneralLinear n F :=
  ((two (initialCoordinates h)).embedding.comp
    (twoLeviEquiv (initialCoordinates h)).symm.toMonoidHom).comp
      (MonoidHom.inl (GeneralLinear a F) (GeneralLinear (n - a) F))

theorem firstBlockEmbedding_inl_inl (h : a ≤ n) (g : GeneralLinear a F) (i j : Fin a) :
    (firstBlockEmbedding h g).val (initialCoordinates h (.inl i))
      (initialCoordinates h (.inl j)) = g.val i j := by
  change ((two (initialCoordinates h)).embedding
    ((twoLeviEquiv (initialCoordinates h)).symm (g, 1))).val
      ((two (initialCoordinates h)).coordinates ⟨0, i⟩)
      ((two (initialCoordinates h)).coordinates ⟨0, j⟩) = _
  rw [embedding_apply]
  exact Matrix.blockDiagonal'_apply_eq _ _ _ _

theorem firstBlockEmbedding_inl_inr (h : a ≤ n) (g : GeneralLinear a F)
    (i : Fin a) (j : Fin (n - a)) :
    (firstBlockEmbedding h g).val (initialCoordinates h (.inl i))
      (initialCoordinates h (.inr j)) = 0 := by
  change ((two (initialCoordinates h)).embedding
    ((twoLeviEquiv (initialCoordinates h)).symm (g, 1))).val
      ((two (initialCoordinates h)).coordinates ⟨0, i⟩)
      ((two (initialCoordinates h)).coordinates ⟨1, j⟩) = _
  rw [embedding_apply]
  exact Matrix.blockDiagonal'_apply_ne _ _ _ (show (0 : Fin 2) ≠ 1 by decide)

theorem firstBlockEmbedding_inr_inl (h : a ≤ n) (g : GeneralLinear a F)
    (i : Fin (n - a)) (j : Fin a) :
    (firstBlockEmbedding h g).val (initialCoordinates h (.inr i))
      (initialCoordinates h (.inl j)) = 0 := by
  change ((two (initialCoordinates h)).embedding
    ((twoLeviEquiv (initialCoordinates h)).symm (g, 1))).val
      ((two (initialCoordinates h)).coordinates ⟨1, i⟩)
      ((two (initialCoordinates h)).coordinates ⟨0, j⟩) = _
  rw [embedding_apply]
  exact Matrix.blockDiagonal'_apply_ne _ _ _ (show (1 : Fin 2) ≠ 0 by decide)

theorem firstBlockEmbedding_inr_inr (h : a ≤ n) (g : GeneralLinear a F)
    (i j : Fin (n - a)) :
    (firstBlockEmbedding h g).val (initialCoordinates h (.inr i))
      (initialCoordinates h (.inr j)) = (1 : Matrix (Fin (n - a)) (Fin (n - a)) F) i j := by
  change ((two (initialCoordinates h)).embedding
    ((twoLeviEquiv (initialCoordinates h)).symm (g, 1))).val
      ((two (initialCoordinates h)).coordinates ⟨1, i⟩)
      ((two (initialCoordinates h)).coordinates ⟨1, j⟩) = _
  rw [embedding_apply]
  exact Matrix.blockDiagonal'_apply_eq _ _ _ _

/-- Entrywise description, independent of coordinate casts. -/
theorem firstBlockEmbedding_entry (h : a ≤ n) (g : GeneralLinear a F) (i j : Fin n) :
    (firstBlockEmbedding h g).val i j =
      if hij : i.val < a ∧ j.val < a then g.val ⟨i.val, hij.1⟩ ⟨j.val, hij.2⟩
      else (1 : Matrix (Fin n) (Fin n) F) i j := by
  obtain ⟨i, rfl⟩ := (initialCoordinates h).surjective i
  obtain ⟨j, rfl⟩ := (initialCoordinates h).surjective j
  cases i with
  | inl i => cases j with
    | inl j => simp [firstBlockEmbedding_inl_inl, i.isLt, j.isLt]
    | inr j => simp [firstBlockEmbedding_inl_inr,
        (initialCoordinates h).injective.eq_iff]
  | inr i => cases j with
    | inl j => simp [firstBlockEmbedding_inr_inl,
        (initialCoordinates h).injective.eq_iff]
    | inr j => simp [firstBlockEmbedding_inr_inr, Matrix.one_apply,
        (initialCoordinates h).injective.eq_iff]

@[simp] theorem firstBlockEmbedding_self (g : GeneralLinear n F) :
    firstBlockEmbedding le_rfl g = g := by
  apply Units.ext
  ext i j
  simp [firstBlockEmbedding_entry, i.isLt, j.isLt]

end FiniteGeneralLinear
