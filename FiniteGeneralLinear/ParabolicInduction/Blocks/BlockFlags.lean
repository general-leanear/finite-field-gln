module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.BlockDecomposition

/-!
# Coordinate flags for block parabolics

The upper block-triangular group is the stabilizer of the nested coordinate
subspaces obtained by taking the blocks in order. Empty blocks are allowed.
This provides the geometric flag corresponding to a block decomposition.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear
namespace BlockDecomposition

variable {F : Type*} [Field F] {n : ℕ}

/-- The ambient coordinates belonging to one block retain exactly that
block's original coordinate indices. -/
def coordinateFiberEquiv (D : BlockDecomposition n) (i : Fin D.length) :
    {x : Fin n // D.index x = i} ≃ Fin (D.size i) :=
  (D.coordinates.symm.subtypeEquiv (fun _ => Iff.rfl)).trans (Equiv.sigmaSubtype i)

/-- Returning a block coordinate to the ambient index uses the specified
coordinate equivalence of the decomposition. -/
theorem coordinateFiberEquiv_symm_val (D : BlockDecomposition n) (i : Fin D.length)
    (a : Fin (D.size i)) :
    ((D.coordinateFiberEquiv i).symm a).val = D.coordinates ⟨i, a⟩ := rfl

/-- The coordinate subspace supported in the blocks through `i`. -/
def coordinateFlag (D : BlockDecomposition n) (i : Fin D.length) :
    Submodule F (Fin n → F) where
  carrier := {v | ∀ x, i < D.index x → v x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb x hx
    simp [ha x hx, hb x hx]
  smul_mem' := by
    intro c a ha x hx
    simp [ha x hx]

/-- The coordinate subspaces form an increasing flag, also when blocks are
empty. -/
theorem coordinateFlag_mono (D : BlockDecomposition n) {i j : Fin D.length} (h : i ≤ j) :
    D.coordinateFlag (F := F) i ≤ D.coordinateFlag j := by
  intro v hv x hx
  exact hv x (lt_of_le_of_lt h hx)

/-- An invertible matrix is upper block triangular exactly when it preserves
every coordinate subspace in the flag. -/
theorem mem_parabolic_iff_preserves_coordinateFlag (D : BlockDecomposition n)
    (g : GeneralLinear n F) :
    g ∈ D.parabolic ↔ ∀ i v, v ∈ D.coordinateFlag i →
      g.val.mulVec v ∈ D.coordinateFlag i := by
  classical
  constructor
  · intro hg i v hv x hx
    change ∑ y, g.val x y * v y = 0
    apply Finset.sum_eq_zero
    intro y hy
    by_cases h : D.index y ≤ i
    · have hzero : g.val x y = 0 := hg (lt_of_le_of_lt h hx)
      rw [hzero, zero_mul]
    · have hzero : v y = 0 := hv y (lt_of_not_ge h)
      rw [hzero, mul_zero]
  · intro h x y hxy
    have hv : Pi.single y (1 : F) ∈ D.coordinateFlag (D.index y) := by
      intro z hz
      have hzy : z ≠ y := by
        intro he
        subst z
        exact lt_irrefl _ hz
      simp [hzy]
    have hz := h (D.index y) (Pi.single y (1 : F)) hv x hxy
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hz

end BlockDecomposition
end FiniteGeneralLinear
