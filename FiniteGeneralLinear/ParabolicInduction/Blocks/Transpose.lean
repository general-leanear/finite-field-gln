module

public import FiniteGeneralLinear.LinearAlgebra.TransposeSimilarity
public import FiniteGeneralLinear.Core.MatrixGroups
public import Mathlib.RepresentationTheory.Character

/-!
# Transpose on finite general linear groups

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F : Type*} [Field F] {n : ℕ}

/-- Transpose, as an involutive bijection of the general linear group. -/
def generalLinearTranspose : GeneralLinear n F ≃ GeneralLinear n F where
  toFun g := ⟨g.val.transpose, g.inv.transpose,
    by rw [← Matrix.transpose_mul, g.inv_val, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, g.val_inv, Matrix.transpose_one]⟩
  invFun g := ⟨g.val.transpose, g.inv.transpose,
    by rw [← Matrix.transpose_mul, g.inv_val, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, g.val_inv, Matrix.transpose_one]⟩
  left_inv g := by apply Units.ext; exact Matrix.transpose_transpose g.val
  right_inv g := by apply Units.ext; exact Matrix.transpose_transpose g.val

@[simp]
theorem generalLinearTranspose_val (g : GeneralLinear n F) :
    (generalLinearTranspose g).val = g.val.transpose := rfl

@[simp]
theorem generalLinearTranspose_symm :
    (generalLinearTranspose (n := n) (F := F)).symm = generalLinearTranspose := rfl

@[simp]
theorem generalLinearTranspose_twice (g : GeneralLinear n F) :
    generalLinearTranspose (generalLinearTranspose g) = g :=
  generalLinearTranspose.symm_apply_apply g

/-- Transposition preserves conjugacy classes. -/
theorem generalLinearTranspose_isConj (g : GeneralLinear n F) :
    IsConj g (generalLinearTranspose g) := by
  obtain ⟨S, hS⟩ := matrix_conjugate_transpose g.val
  apply isConj_iff.mpr
  refine ⟨S, ?_⟩
  apply Units.ext
  exact hS

/-- All characters are invariant under transposition. -/
theorem generalLinearTranspose_character {k V : Type*} [Field k]
    [AddCommGroup V] [Module k V] (ρ : Representation k (GeneralLinear n F) V)
    (g : GeneralLinear n F) : ρ.character (generalLinearTranspose g) = ρ.character g := by
  obtain ⟨S, hS⟩ := isConj_iff.mp (generalLinearTranspose_isConj g)
  rw [← hS, Representation.char_conj]

end FiniteGeneralLinear
