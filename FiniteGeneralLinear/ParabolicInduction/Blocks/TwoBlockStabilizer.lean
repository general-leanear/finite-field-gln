module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.TwoBlocks

/-!
# Parabolic subgroups fixing a matrix with a zero block of rows

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.BlockDecomposition

variable {F : Type*} [Field F] {n a b : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n)

/-- An upper block triangular matrix with identity first block fixes a matrix
whose second block of rows is zero.
-/
theorem two_mul_eq_self_of_first_block_one
    (g : (two e).parabolic (F := F)) (hg : (two e).projection g 0 = 1)
    (X : Matrix (Fin n) (Fin n) F) (hX : ∀ i j, X (e (.inr i)) j = 0) :
    g.val.val * X = X := by
  have hdiag (i j : Fin a) : g.val.val (e (.inl i)) (e (.inl j)) =
      (1 : Matrix (Fin a) (Fin a) F) i j :=
    congrFun (congrFun (congrArg (fun u : GeneralLinear a F => u.val) hg) i) j
  have hlower (i : Fin b) (j : Fin a) : g.val.val (e (.inr i)) (e (.inl j)) = 0 :=
    congrFun (congrFun ((mem_two_parabolic e g.val).mp g.property) i) j
  ext i j
  obtain ⟨i, rfl⟩ := e.surjective i
  rw [Matrix.mul_apply, ← Equiv.sum_comp e]
  cases i with
  | inl i => simp [Fintype.sum_sum_type, hX, hdiag, Matrix.one_apply]
  | inr i => simp [Fintype.sum_sum_type, hX, hlower]

/-- The unipotent radical fixes every matrix with zero second block of rows. -/
theorem two_kernel_fixes (u : (two e).projection (F := F) |>.ker)
    (X : Matrix (Fin n) (Fin n) F) (hX : ∀ i j, X (e (.inr i)) j = 0) :
    u.val.val.val * X = X := by
  apply two_mul_eq_self_of_first_block_one e u.val _ X hX
  exact congrFun u.property 0

/-- The second Levi factor also fixes these matrices. -/
theorem two_second_factor_fixes (h : GeneralLinear b F)
    (X : Matrix (Fin n) (Fin n) F) (hX : ∀ i j, X (e (.inr i)) j = 0) :
    ((two e).embedding ((twoLeviEquiv e).symm (1, h))).val * X = X := by
  apply two_mul_eq_self_of_first_block_one e ((two e).sectionHom _ ) _ X hX
  rw [(two e).projection_section]
  rfl

end FiniteGeneralLinear.BlockDecomposition
