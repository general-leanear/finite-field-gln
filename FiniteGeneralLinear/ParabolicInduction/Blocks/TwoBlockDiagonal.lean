module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.TwoBlocks
public import FiniteGeneralLinear.LinearAlgebra.BlockTriangularUnits

/-! # Diagonal block embeddings in arbitrary coordinates

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.BlockDecomposition

variable {F : Type*} [Field F] {a b N : ℕ}
  (e : Fin a ⊕ Fin b ≃ Fin N)

/-- Embed a pair of general-linear matrices diagonally in the two-block parabolic. -/
def twoSection : GeneralLinear a F × GeneralLinear b F →* (two e).parabolic (F := F) :=
  (two e).sectionHom.comp (twoLeviEquiv e).symm.toMonoidHom

theorem twoSection_projection (g : GeneralLinear a F × GeneralLinear b F) :
    twoLeviEquiv e ((two e).projection (twoSection e g)) = g := by
  simp [twoSection]

theorem twoSection_entry (g : GeneralLinear a F × GeneralLinear b F)
    (i j : Fin a ⊕ Fin b) :
    (twoSection e g).val.val (e i) (e j) = Matrix.fromBlocks g.1.val 0 0 g.2.val i j := by
  cases i with
  | inl i => cases j with
    | inl j => exact (two e).embedding_apply _ ⟨0, i⟩ ⟨0, j⟩
    | inr j =>
      exact ((two e).embedding_apply _ ⟨0, i⟩ ⟨1, j⟩).trans
        (Matrix.blockDiagonal'_apply_ne _ _ _ (by norm_num))
  | inr i => cases j with
    | inl j =>
      exact ((two e).embedding_apply _ ⟨1, i⟩ ⟨0, j⟩).trans
        (Matrix.blockDiagonal'_apply_ne _ _ _ (by norm_num))
    | inr j => exact (two e).embedding_apply _ ⟨1, i⟩ ⟨1, j⟩

theorem twoSection_val (g : GeneralLinear a F × GeneralLinear b F) :
    (twoSection e g).val = blockTriangularAt e g.1 g.2 0 := by
  apply Units.ext
  ext i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  rw [twoSection_entry, blockTriangularAt_entry]

end FiniteGeneralLinear.BlockDecomposition
