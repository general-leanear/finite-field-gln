module

public import FiniteGeneralLinear.Core.MatrixGroups
public import FiniteGeneralLinear.ParabolicInduction.Bruhat.ParameterMatrices
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Block permutation matrices (§§2.3, 3.1)

The matrix associated to `w` has its nonzero entry in column `j` at row `w j`.
This is the thesis's convention, which reverses mathlib's `Perm.permMatrix`.

## References

- Carmon2023, Definitions 3.6–3.7, Theorem 3.8, Lemma 3.11 and
Theorem 3.12 (parameter matrices
  and Bruhat representatives); Math738Lectures, Chapter 4, section on parabolic induction.
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {F : Type*} [Field F] {n : ℕ}

/-- The permutation-matrix homomorphism with the column-to-row convention. -/
def permutationMatrix : Equiv.Perm (Fin n) →* GeneralLinear n F :=
  (Matrix.permMatrixHom (R := F)).toHomUnits

/-- Definition 2.16: the Weyl subgroup. -/
def weyl (n : ℕ) : Subgroup (GeneralLinear n F) :=
  (permutationMatrix (F := F) (n := n)).range

theorem permutationMatrix_injective :
    Function.Injective (permutationMatrix (F := F) (n := n)) := by
  intro w w' h
  apply Equiv.ext
  intro j
  have he := congrArg (fun g : GeneralLinear n F => g.val (w j) j) h
  change w.symm.toPEquiv.toMatrix (w j) j = w'.symm.toPEquiv.toMatrix (w j) j at he
  simpa [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.symm_apply_eq] using he

/-- The Weyl subgroup is the symmetric group on the standard basis. -/
noncomputable def weylEquiv (n : ℕ) : Equiv.Perm (Fin n) ≃* weyl (F := F) n :=
  MonoidHom.ofInjective (f := permutationMatrix (F := F)) permutationMatrix_injective

/-- Conjugation by a permutation matrix permutes both indices. -/
theorem permutationMatrix_conjugate (w : Equiv.Perm (Fin n))
    (g : Matrix (Fin n) (Fin n) F) :
    (permutationMatrix (F := F) w).val * g * (permutationMatrix w⁻¹).val =
      g.submatrix w.symm w.symm := by
  change w⁻¹.toPEquiv.toMatrix * g * (w⁻¹)⁻¹.toPEquiv.toMatrix = _
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  rfl

namespace ParameterMatrix

variable {μ ν : Composition n}

/-- The matrix `w_A` defined after Remark 3.10. -/
def representative (A : ParameterMatrix μ ν) : GeneralLinear n F :=
  permutationMatrix A.permutation

theorem representative_mem_weyl (A : ParameterMatrix μ ν) :
    A.representative (F := F) ∈ weyl n := ⟨A.permutation, rfl⟩

/-- Lemma 3.11, entrywise, including all four block indices and the two
internal cell indices through `Cell`.
-/
theorem conjugate_entry (A : ParameterMatrix μ ν)
    (g : Matrix (Fin n) (Fin n) F) (c d : A.Cell) :
    ((A.representative (F := F)).val * g * ((A.representative (F := F))⁻¹).val)
        (A.rowEquiv c) (A.rowEquiv d) =
      g (A.columnEquiv c) (A.columnEquiv d) := by
  rw [representative, ← map_inv permutationMatrix, permutationMatrix_conjugate]
  simp [Matrix.submatrix_apply, permutation]

end ParameterMatrix

end FiniteGeneralLinear
