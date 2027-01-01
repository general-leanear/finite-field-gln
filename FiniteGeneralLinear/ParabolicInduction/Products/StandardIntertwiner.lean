module

public import FiniteGeneralLinear.FiniteGroup.Induction.InductionIntertwiner
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorProduct
public import FiniteGeneralLinear.ParabolicInduction.Blocks.TwoBlocks
public import FiniteGeneralLinear.ParabolicInduction.Blocks.BlockPermutations

/-! # The standard intertwining operator for two general linear blocks

Both induced representations use the same ambient `GL_(n+m)`. The source has
blocks `(m,n)`, the target has blocks `(n,m)`, and the Weyl element interchanges
the two blocks without reversing either internally. The operator is defined by
subgroup averaging with the double-coset normalization.

## References

- SoudryZelingher2023, §3A (standard intertwining operator); Math738Lectures, Chapter 8, §8.1
  (operator formula).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.ParabolicInduction

open scoped TensorProduct
open BlockDecomposition

variable {F : Type*} [Field F] {n m N : ℕ}

/-- Consecutive target coordinates, with the first representation preceding the second. -/
abbrev targetCoordinates (n m : ℕ) : Fin n ⊕ Fin m ≃ Fin (n + m) := finSumFinEquiv

/-- Consecutive source coordinates, with the second representation preceding the first. -/
abbrev sourceCoordinates (n m : ℕ) : Fin m ⊕ Fin n ≃ Fin (n + m) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm m n))

/-- The two-block decomposition in the target order of the standard intertwining operator. -/
abbrev targetBlocks (n m : ℕ) := two (targetCoordinates n m)
/-- The two-block decomposition in the reversed source order of the standard intertwining
operator. -/
abbrev sourceBlocks (n m : ℕ) := two (sourceCoordinates n m)

/-- Send the initial `n` coordinates to the final `n` coordinates. -/
def swapPermutation (n m : ℕ) : Equiv.Perm (Fin (n + m)) :=
  (targetCoordinates n m).symm.trans
    ((Equiv.sumComm (Fin n) (Fin m)).trans (sourceCoordinates n m))

@[simp] theorem swapPermutation_coordinates (i : Fin n ⊕ Fin m) :
    swapPermutation n m (targetCoordinates n m i) = sourceCoordinates n m i.swap := by
  simp [swapPermutation]

/-- The matrix `[0,I_m; I_n,0]` appearing in the standard operator. -/
def swapMatrix (n m : ℕ) : GeneralLinear (n + m) F := permutationMatrix (swapPermutation n m)

theorem swapMatrix_conjugate_entry (g : GeneralLinear (n + m) F)
    (i j : Fin n ⊕ Fin m) :
    (swapMatrix n m * g * (swapMatrix n m)⁻¹).val
      (sourceCoordinates n m i.swap) (sourceCoordinates n m j.swap) =
        g.val (targetCoordinates n m i) (targetCoordinates n m j) := by
  change (((permutationMatrix (swapPermutation n m)).val * g.val *
    ((permutationMatrix (swapPermutation n m))⁻¹).val) :
      Matrix (Fin (n + m)) (Fin (n + m)) F) _ _ = _
  rw [← map_inv, permutationMatrix_conjugate]
  rw [← swapPermutation_coordinates i, ← swapPermutation_coordinates j]
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The tensor product on the two diagonal blocks, inflated to the parabolic. -/
def blockInducing (e : Fin n ⊕ Fin m ≃ Fin N)
    (π : Representation ℂ (GeneralLinear n F) V)
    (σ : Representation ℂ (GeneralLinear m F) W) :
    Representation ℂ ((two e).parabolic (F := F)) (V ⊗[ℂ] W) :=
  (externalTensor π σ).comp ((twoLeviEquiv e).toMonoidHom.comp (two e).projection)

/-- Parabolically induce the external tensor product of two representations in the coordinates
`e`. -/
abbrev blockInduction (e : Fin n ⊕ Fin m ≃ Fin N)
    (π : Representation ℂ (GeneralLinear n F) V)
    (σ : Representation ℂ (GeneralLinear m F) W) :=
  induced (two e).parabolic (blockInducing e π σ)

/-- The intersection subgroup determining the standard intertwining operator between the two block
orders. -/
abbrev sourceIntersection (n m : ℕ) :=
  intertwinerIntersection (sourceBlocks n m).parabolic
    (targetBlocks n m).parabolic (swapMatrix (F := F) n m)

/-- The Weyl element interchanges the two Levi projections on the intersection. -/
theorem intersection_projection (a : sourceIntersection (F := F) n m) :
    twoLeviEquiv (sourceCoordinates n m)
      ((sourceBlocks n m).projection
        (intertwinerIntersectionSource (sourceBlocks n m).parabolic
          (targetBlocks n m).parabolic (swapMatrix n m) a)) =
      (twoLeviEquiv (targetCoordinates n m) ((targetBlocks n m).projection a.val)).swap := by
  apply Prod.ext <;> apply Units.ext <;> ext i j
  · exact swapMatrix_conjugate_entry a.val.val (Sum.inr i) (Sum.inr j)
  · exact swapMatrix_conjugate_entry a.val.val (Sum.inl i) (Sum.inl j)

variable (π : Representation ℂ (GeneralLinear n F) V)
  (σ : Representation ℂ (GeneralLinear m F) W)

/-- Swapping tensor factors is compatible with the inducing actions on the intersection. -/
theorem tensorSwap_intersection (a : sourceIntersection (F := F) n m) (v : W ⊗[ℂ] V) :
    TensorProduct.comm ℂ W V
      (blockInducing (sourceCoordinates n m) σ π
        (intertwinerIntersectionSource (sourceBlocks n m).parabolic
          (targetBlocks n m).parabolic (swapMatrix n m) a) v) =
      blockInducing (targetCoordinates n m) π σ a.val (TensorProduct.comm ℂ W V v) := by
  change TensorProduct.comm ℂ W V (externalTensor σ π _ v) = externalTensor π σ _ _
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [intersection_projection]
  induction v using TensorProduct.inductionOn with
  | tmul w v => rfl
  | add v w hv hw => simp only [map_add, hv, hw]

variable [Fintype F]

open Classical in
/-- The standard operator from `σ ◦ π` to `π ◦ σ`. -/
def standardIntertwiner :
    (blockInduction (sourceCoordinates n m) σ π).IntertwiningMap
      (blockInduction (targetCoordinates n m) π σ) :=
  inductionIntertwiner (sourceBlocks n m).parabolic (targetBlocks n m).parabolic
    (blockInducing (sourceCoordinates n m) σ π)
    (blockInducing (targetCoordinates n m) π σ)
    (swapMatrix n m) (TensorProduct.comm ℂ W V).toLinearMap

open Classical in
/-- The delta-section test fixes the operator's normalization and tensor-factor order. -/
theorem standardIntertwiner_delta (v : W ⊗[ℂ] V) :
    (standardIntertwiner π σ
      (inductionDelta (blockInducing (sourceCoordinates n m) σ π) v)).val
        (swapMatrix n m)⁻¹ = TensorProduct.comm ℂ W V v :=
  inductionIntertwiner_delta _ _ _ _ _ _ (tensorSwap_intersection π σ) v

open Classical in
/-- The standard operator is nonzero whenever its tensor space is nonzero. -/
theorem standardIntertwiner_ne_zero [Nontrivial (W ⊗[ℂ] V)] :
    standardIntertwiner π σ ≠ 0 := by
  apply inductionIntertwiner_ne_zero _ _ _ _ _ _ (tensorSwap_intersection π σ)
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : W ⊗[ℂ] V)
  apply hv
  apply (TensorProduct.comm ℂ W V).injective
  have he := congrArg (fun L : W ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] W => L v) h
  simpa using he

end FiniteGeneralLinear.ParabolicInduction
