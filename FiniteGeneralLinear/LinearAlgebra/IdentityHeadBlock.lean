module

public import FiniteGeneralLinear.LinearAlgebra.BlockTriangularUnits
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Decomposing an invertible matrix with an identity head block

## References

- Related block normalization in CarmonZelingher2026, §3.3.2, proof
of Theorem 3.19; Carmon2023,
  Theorem 6.16 (deleted-column Jacquet space).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F I T N : Type*} [Field F] [Fintype I] [DecidableEq I]
  [Fintype T] [DecidableEq T] [Fintype N] [DecidableEq N]

/-- An invertible upper block matrix with identity leading block has an invertible trailing
block. -/
theorem exists_identity_head_block (u : (Matrix (I ⊕ T) (I ⊕ T) F)ˣ)
    (hhead : ∀ i j, u.val (.inl i) (.inl j) = (1 : Matrix I I F) i j)
    (hbottom : ∀ t i, u.val (.inr t) (.inl i) = 0) :
    ∃ (b : (Matrix T T F)ˣ) (X : Matrix I T F), u = blockTriangularUnit 1 b X := by
  let X := u.val.toBlocks₁₂
  let B := u.val.toBlocks₂₂
  have hA : u.val.toBlocks₁₁ = 1 := Matrix.ext hhead
  have hC : u.val.toBlocks₂₁ = 0 := Matrix.ext hbottom
  have hu : u.val = Matrix.fromBlocks 1 X 0 B := by
    simpa only [hA, hC] using (Matrix.fromBlocks_toBlocks u.val).symm
  have hB : IsUnit B := (Matrix.isUnit_fromBlocks_zero₂₁.mp (hu ▸ u.isUnit)).2
  obtain ⟨b, hb⟩ := hB
  refine ⟨b, X, Units.ext ?_⟩
  rw [blockTriangularUnit_val, hb]
  exact hu

/-- The same decomposition in any specified ambient coordinates. -/
theorem exists_identity_head_block_at (e : I ⊕ T ≃ N) (u : (Matrix N N F)ˣ)
    (hhead : ∀ i j, u.val (e (.inl i)) (e (.inl j)) = (1 : Matrix I I F) i j)
    (hbottom : ∀ t i, u.val (e (.inr t)) (e (.inl i)) = 0) :
    ∃ (b : (Matrix T T F)ˣ) (X : Matrix I T F), u = blockTriangularAt e 1 b X := by
  let u' := (matrixUnitReindex e).symm u
  have he (a b : I ⊕ T) : u'.val a b = u.val (e a) (e b) := by
    have h := matrixUnitReindex_entry e u' a b
    simp only [u', MulEquiv.apply_symm_apply] at h
    exact h.symm
  obtain ⟨b, X, hX⟩ := exists_identity_head_block u'
    (fun i j => (he (.inl i) (.inl j)).trans (hhead i j))
    (fun t i => (he (.inr t) (.inl i)).trans (hbottom t i))
  refine ⟨b, X, ?_⟩
  change u = matrixUnitReindex e (blockTriangularUnit 1 b X)
  rw [← hX]
  exact ((matrixUnitReindex e).apply_symm_apply u).symm

end FiniteGeneralLinear
