module

public import FiniteGeneralLinear.LinearAlgebra.BlockTriangularUnits
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Basis.Submodule

/-! # Normalizing a nonzero coefficient column

The change of basis in Carmon's Lemma 4.10, for a coefficient block
of
width one: put the given nonzero coefficient vector in a specified row
of an invertible matrix. Conjugating the leading identity block by that
matrix sends the coefficient to the corresponding coordinate vector.
All matrices here have entries in the coefficient field.

## References

- Related matrix normalization in CarmonZelingher2026, §3.3.2, proof
of Theorem 3.19; compare
  Carmon2023, §3.12, proof of Theorem 3.12.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F I T : Type*} [Field F] [Fintype I] [DecidableEq I]
  [Fintype T] [DecidableEq T]

/-- The general finite-coordinate form of transitivity on nonzero vectors. -/
theorem exists_matrix_mulVec_eq {x y : I → F} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g : (Matrix I I F)ˣ, g.val.mulVec x = y := by
  let ex := LinearEquiv.toSpanNonzeroSingleton F (I → F) x hx
  let ey := LinearEquiv.toSpanNonzeroSingleton F (I → F) y hy
  obtain ⟨e, he⟩ := Submodule.exists_linearEquiv_restrict_eq (ex.symm.trans ey)
  have hxy : e x = y := by
    have h := he (ex 1)
    change (ey (ex.symm (ex 1))).val = e (ex 1).val at h
    rw [ex.symm_apply_apply] at h
    simpa [ex, ey] using h.symm
  let g := Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
  refine ⟨g, ?_⟩
  have h := congrArg (fun z : LinearMap.GeneralLinearGroup F (I → F) => z.val x)
    (Matrix.GeneralLinearGroup.toLin.apply_symm_apply
      (LinearMap.GeneralLinearGroup.ofLinearEquiv e))
  exact h.trans hxy

/-- Prescribe any nonzero row in an invertible matrix. -/
theorem exists_invertible_with_row (γ : I → F) (hγ : γ ≠ 0) (r : I) :
    ∃ g : (Matrix I I F)ˣ, g.val r = γ := by
  classical
  have hs : (Pi.single r (1 : F) : I → F) ≠ 0 := by
    intro he
    have hh := congrFun he r
    simp only [Pi.single_eq_same, Pi.zero_apply, one_ne_zero] at hh
  obtain ⟨g, hg⟩ := exists_matrix_mulVec_eq hs hγ
  let g' : (Matrix I I F)ˣ := ⟨g.val.transpose, g.inv.transpose,
    by rw [← Matrix.transpose_mul, g.inv_val, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, g.val_inv, Matrix.transpose_one]⟩
  refine ⟨g', ?_⟩
  funext i
  have hh := congrFun hg i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, g'] using hh

/-- The inverse change of basis turns the given row into one coordinate. -/
theorem exists_normalizing_row_matrix (γ : I → F) (hγ : γ ≠ 0) (r : I) :
    ∃ g : (Matrix I I F)ˣ,
      ∀ x : I → F, dotProduct γ (g.inv.mulVec x) = x r := by
  obtain ⟨g, hg⟩ := exists_invertible_with_row γ hγ r
  refine ⟨g, ?_⟩
  intro x
  have he : Matrix.vecMul γ g.inv = Pi.single r 1 := by
    funext i
    have hh := congrArg (fun A : Matrix I I F => A r i) g.val_inv
    rw [Matrix.mul_apply] at hh
    change (∑ j, γ j * g.inv j i) = _
    rw [← hg]
    simpa only [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using hh
  rw [Matrix.dotProduct_mulVec, he]
  simp [dotProduct, Pi.single_apply]

/-- The block conjugation used to normalize the first tail column. -/
theorem identity_head_block_conjugation (g : (Matrix I I F)ˣ)
    (X : Matrix I T F) (B : Matrix T T F) :
    (blockDiagonalUnit g (1 : (Matrix T T F)ˣ)).inv * Matrix.fromBlocks 1 X 0 B *
        (blockDiagonalUnit g (1 : (Matrix T T F)ˣ)).val =
      Matrix.fromBlocks 1 (g.inv * X) 0 B := by
  change Matrix.fromBlocks g.inv 0 0 1 * Matrix.fromBlocks 1 X 0 B *
    Matrix.fromBlocks g.val 0 0 1 = _
  simp [Matrix.fromBlocks_multiply]

/-- The coefficient becomes the chosen coordinate after the actual block
conjugation, uniformly in the unipotent and tail variables.
-/
theorem exists_normalizing_block_conjugation (γ : I → F) (hγ : γ ≠ 0) (r : I) (t : T) :
    ∃ g : (Matrix I I F)ˣ, ∀ (X : Matrix I T F) (B : Matrix T T F),
      dotProduct γ (fun i =>
        (((blockDiagonalUnit g (1 : (Matrix T T F)ˣ)).inv * Matrix.fromBlocks 1 X 0 B *
          (blockDiagonalUnit g (1 : (Matrix T T F)ˣ)).val : Matrix (I ⊕ T) (I ⊕ T) F)
            (.inl i) (.inr t))) = X r t := by
  obtain ⟨g, hg⟩ := exists_normalizing_row_matrix γ hγ r
  refine ⟨g, fun X B => ?_⟩
  rw [identity_head_block_conjugation]
  change dotProduct γ (g.inv.mulVec (fun i => X i t)) = X r t
  exact hg _

end FiniteGeneralLinear
