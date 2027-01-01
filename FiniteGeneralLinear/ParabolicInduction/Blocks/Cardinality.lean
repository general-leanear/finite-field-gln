module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.UnipotentCardinality
public import Mathlib.GroupTheory.Index

/-! # The order of a block parabolic

The diagonal projection is surjective, with the block-unipotent radical
as kernel. The finite-group order formula therefore separates its free
upper entries from the orders of its diagonal blocks.

## References

- Carmon2023, §3.1, the block parabolic construction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

namespace BlockDecomposition
variable {F : Type*} [Field F] [Finite F] {n : ℕ}
/-- A parabolic has its radical order times the product of its general-linear block orders. -/
theorem card_parabolic (D : BlockDecomposition n) :
    Nat.card (D.parabolic (F := F)) =
      Nat.card F ^ Fintype.card D.UpperPositions *
        ∏ i, Nat.card (GeneralLinear (D.size i) F) := by
  classical
  let := Fintype.ofFinite F
  rw [← Subgroup.card_ker_mul_card_of_surjective (D.projection_surjective (F := F))]
  congr 1
  · simpa only [Nat.card_eq_fintype_card] using D.card_unipotent (F := F)
  · change Nat.card (∀ i, GeneralLinear (D.size i) F) = _
    simp only [Nat.card_eq_fintype_card, Fintype.card_pi]
end BlockDecomposition

end FiniteGeneralLinear
