module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.TwoBlockTriangular
public import FiniteGeneralLinear.ParabolicInduction.Blocks.UnipotentCardinality

/-! # Matrix coordinates on the two-block unipotent radical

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

/-- The upper block unipotent element with parameter `X`, as an element of the Levi projection's
kernel. -/
def twoUpperKernel (X : Matrix (Fin a) (Fin b) F) : ((two e).projection (F := F)).ker :=
  ⟨triangularParabolic e 1 1 X, by
    rw [MonoidHom.mem_ker, projection_triangularParabolic]
    funext i
    fin_cases i <;> rfl⟩

@[simp] theorem twoUpperKernel_val (X : Matrix (Fin a) (Fin b) F) :
    (twoUpperKernel e X).val.val = upperBlockAt e X := by
  simp [twoUpperKernel, triangularParabolic, blockTriangularAt, blockTriangularUnit, upperBlockAt]

/-- Parametrize the kernel of the two-block Levi projection by its upper-right rectangular block. -/
def twoUpperKernelEquiv : Matrix (Fin a) (Fin b) F ≃ ((two e).projection (F := F)).ker where
  toFun := twoUpperKernel e
  invFun u := (twoMatrix e u.val.val.val).toBlocks₁₂
  left_inv X := by
    ext x y
    change (twoUpperKernel e X).val.val.val (e (.inl x)) (e (.inr y)) = X x y
    rw [twoUpperKernel_val, upperBlockAt_entry]
    rfl
  right_inv u := by
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    apply Matrix.submatrix_injective e.surjective e.surjective
    change twoMatrix e (twoUpperKernel e ((twoMatrix e u.val.val.val).toBlocks₁₂)).val.val.val =
      twoMatrix e u.val.val.val
    rw [twoUpperKernel_val]
    have hu := twoMatrix_parabolic e u.val
    have hzero : (two e).projection u.val 0 = 1 := congrFun u.property 0
    have hone : (two e).projection u.val 1 = 1 := congrFun u.property 1
    simp only [twoLeviEquiv_apply, hzero, hone, Units.val_one] at hu
    rw [hu]
    ext x y
    exact upperBlockAt_entry e _ x y

open Classical in
theorem two_card_upperPositions :
    Fintype.card (two (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b))).UpperPositions = a * b := by
  have he := (two (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b))).square_degree_eq_upper_and_blocks
  rw [Fin.sum_univ_two] at he
  change (a + b) ^ 2 =
    2 * Fintype.card (two (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b))).UpperPositions +
      (a ^ 2 + b ^ 2) at he
  nlinarith

end FiniteGeneralLinear.BlockDecomposition
