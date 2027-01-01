module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.TwoBlockMatrix

/-! # The Levi projection of an explicit block triangular matrix

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.BlockDecomposition

variable {F : Type*} [Field F] {a b n : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n)

/-- An element of the two-block parabolic with diagonal blocks `g`, `h` and upper-right block
`X`. -/
def triangularParabolic (g : GeneralLinear a F) (h : GeneralLinear b F)
    (X : Matrix (Fin a) (Fin b) F) : (two e).parabolic (F := F) :=
  ⟨blockTriangularAt e g h X, by
    rw [mem_two_parabolic, twoMatrix_blockTriangularAt]
    rfl⟩

/-- The Levi projection of a two-block triangular matrix is its ordered pair of diagonal blocks. -/
theorem projection_triangularParabolic (g : GeneralLinear a F) (h : GeneralLinear b F)
    (X : Matrix (Fin a) (Fin b) F) :
    (two e).projection (triangularParabolic e g h X) =
      (piFinTwoEquiv _).symm (g, h) := by
  funext i
  fin_cases i
  · apply Units.ext
    ext x y
    change (blockTriangularAt e g h X).val (e (.inl x)) (e (.inl y)) = g.val x y
    exact blockTriangularAt_entry e g h X (.inl x) (.inl y)
  · apply Units.ext
    ext x y
    change (blockTriangularAt e g h X).val (e (.inr x)) (e (.inr y)) = h.val x y
    exact blockTriangularAt_entry e g h X (.inr x) (.inr y)

end FiniteGeneralLinear.BlockDecomposition
