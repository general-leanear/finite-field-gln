module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.TwoBlockDiagonal

/-! # Matrix formulas for a two-block parabolic

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

namespace FiniteGeneralLinear.BlockDecomposition

variable {F : Type*} [Field F] {a b N : ℕ} (e : Fin a ⊕ Fin b ≃ Fin N)

theorem twoMatrix_mul (g h : Matrix (Fin N) (Fin N) F) :
    twoMatrix e (g * h) = twoMatrix e g * twoMatrix e h :=
  (Matrix.submatrix_mul_equiv g h e e e).symm

theorem twoMatrix_parabolic (p : (two e).parabolic (F := F)) :
    twoMatrix e p.val.val = Matrix.fromBlocks
      ((twoLeviEquiv e ((two e).projection p)).1).val
      ((twoMatrix e p.val.val).toBlocks₁₂) 0
      ((twoLeviEquiv e ((two e).projection p)).2).val := by
  ext i j
  cases i with
  | inl i => cases j <;> rfl
  | inr i => cases j with
    | inl j => exact congrFun (congrFun ((mem_two_parabolic e p.val).mp p.property) i) j
    | inr j => rfl

theorem twoMatrix_blockTriangularAt (g : GeneralLinear a F) (h : GeneralLinear b F)
    (X : Matrix (Fin a) (Fin b) F) :
    twoMatrix e (blockTriangularAt e g h X).val = Matrix.fromBlocks g.val X 0 h.val :=
  funext fun i => funext fun j => blockTriangularAt_entry e g h X i j

end FiniteGeneralLinear.BlockDecomposition
