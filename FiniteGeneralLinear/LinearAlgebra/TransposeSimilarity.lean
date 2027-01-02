module

public import FiniteGeneralLinear.LinearAlgebra.EndomorphismPairing
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Similarity of a matrix and its transpose

The Gram matrix of a perfect self-adjointness pairing conjugates a matrix to
its transpose. The construction works over every field, including finite fields.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open LinearMap (BilinForm)

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- Every square matrix over a field is similar to its transpose.

Reference: Related linear-algebra argument for induction commutativity:
Carmon2023, Chapter 3,
Proposition 3.4.
-/
theorem matrix_conjugate_transpose (A : Matrix ι ι K) :
    ∃ S : Matrix.GeneralLinearGroup ι K,
      (S : Matrix ι ι K) * A * (S⁻¹ : Matrix.GeneralLinearGroup ι K) = A.transpose := by
  obtain ⟨B, hB, hT⟩ := exists_nondegenerate_endomorphism_pairing A.toLin'
  have hdet : B.toMatrix'.det ≠ 0 :=
    Matrix.nondegenerate_iff_det_ne_zero.mp (BilinForm.nondegenerate_toMatrix'_iff.mpr hB)
  let S := Matrix.GeneralLinearGroup.mkOfDetNeZero B.toMatrix' hdet
  refine ⟨S, ?_⟩
  have hc : B.compLeft A.toLin' = B.compRight A.toLin' := by
    apply BilinForm.ext
    intro x y
    exact hT x y
  have hm : A.transpose * B.toMatrix' = B.toMatrix' * A := by
    simpa only [BilinForm.toMatrix'_compLeft, BilinForm.toMatrix'_compRight,
      Matrix.toLin'_apply', Matrix.toMatrix'_mulVecLin] using congrArg BilinForm.toMatrix' hc
  change B.toMatrix' * A * (S⁻¹ : Matrix.GeneralLinearGroup ι K) = _
  rw [← hm, mul_assoc]
  change A.transpose * ((S : Matrix ι ι K) * (S⁻¹ : Matrix.GeneralLinearGroup ι K)) = _
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

end FiniteGeneralLinear
