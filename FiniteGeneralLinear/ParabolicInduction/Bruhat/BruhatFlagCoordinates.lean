module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.BlockFlags
public import FiniteGeneralLinear.ParabolicInduction.Mackey.UnsplitRows

/-!
# Simultaneous flag coordinates in a Bruhat cell

Factor a relative-position matrix as a row-parabolic element, the table
permutation, and a column-parabolic element. Changing coordinates by the
row-parabolic factor preserves the original flag. In the new coordinates,
the second flag consists of the table columns in their given order.

For a surviving cuspidal cell each row lies in one column, so these
coordinates exhibit the common, middle, and paired layers as sums of
whole original cuspidal blocks. This keeps the original row labels in
the cuspidal-support comparison.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F : Type*} [Field F] {n : ℕ}

/-- Every parabolic element preserves membership in each coordinate flag
stage in both directions. -/
theorem BlockDecomposition.mulVec_mem_coordinateFlag_iff (D : BlockDecomposition n)
    (p : D.parabolic (F := F)) (i : Fin D.length) (v : Fin n → F) :
    p.val.val.mulVec v ∈ D.coordinateFlag i ↔ v ∈ D.coordinateFlag i := by
  constructor
  · intro h
    have h' := (D.mem_parabolic_iff_preserves_coordinateFlag (p⁻¹).val).mp
      (p⁻¹).property i _ h
    simpa only [Subgroup.coe_inv, Matrix.mulVec_mulVec,
      Units.inv_mul, Matrix.one_mulVec] using h'
  · exact (D.mem_parabolic_iff_preserves_coordinateFlag p.val).mp p.property i v

/-- A permutation matrix permutes vector coordinates by its inverse. -/
theorem permutationMatrix_mulVec (w : Equiv.Perm (Fin n)) (v : Fin n → F) :
    (permutationMatrix (F := F) w).val.mulVec v = v ∘ w.symm :=
  PEquiv.toMatrix_toPEquiv_mulVec w.symm v

namespace ParameterMatrix

variable {μ ν : Composition n}

/-- The inverse table permutation reads a row coordinate at the
corresponding column coordinate. -/
theorem representative_inv_mulVec_column (A : ParameterMatrix μ ν)
    (v : Fin n → F) (c : A.Cell) :
    ((A.representative (F := F))⁻¹).val.mulVec v (A.columnEquiv c) = v (A.rowEquiv c) := by
  rw [representative, ← map_inv permutationMatrix, permutationMatrix_mulVec]
  change v (A.permutation (A.columnEquiv c)) = _
  rw [A.permutation_columnEquiv]

/-- In table coordinates, the conjugated second flag consists precisely
of the cells in its initial columns. -/
theorem representative_inv_mem_coordinateFlag_iff (A : ParameterMatrix μ ν)
    (j : Fin ν.length) (v : Fin n → F) :
    ((A.representative (F := F))⁻¹).val.mulVec v ∈
        (BlockDecomposition.ofComposition ν).coordinateFlag j ↔
      ∀ c : A.Cell, j < c.2.1 → v (A.rowEquiv c) = 0 := by
  change (∀ x, j < ν.index x → _) ↔ _
  constructor
  · intro h c hc
    have he := h (A.columnEquiv c) (by simpa only [A.columnEquiv_index] using hc)
    rwa [A.representative_inv_mulVec_column] at he
  · intro h x hx
    obtain ⟨c, rfl⟩ := A.columnEquiv.surjective x
    rw [A.representative_inv_mulVec_column]
    exact h c (by simpa only [A.columnEquiv_index] using hx)

/-- An arbitrary representative of a Bruhat cell has the same simultaneous
flag coordinates after a change preserving the original row flag. -/
theorem exists_row_parabolic_flag_coordinates (A : ParameterMatrix μ ν)
    (g : GeneralLinear n F)
    (hg : g ∈ DoubleCoset.doubleCoset A.representative
      (parabolic (F := F) μ) (parabolic (F := F) ν)) :
    ∃ p : parabolic (F := F) μ, ∀ (j : Fin ν.length) (v : Fin n → F),
      (g⁻¹).val.mulVec v ∈ (BlockDecomposition.ofComposition ν).coordinateFlag j ↔
        ∀ c : A.Cell, j < c.2.1 → (p.val⁻¹).val.mulVec v (A.rowEquiv c) = 0 := by
  obtain ⟨p, hp, q, hq, he⟩ := DoubleCoset.mem_doubleCoset.mp hg
  refine ⟨⟨p, hp⟩, ?_⟩
  intro j v
  have hmat : (g⁻¹).val.mulVec v = (q⁻¹).val.mulVec
      ((A.representative⁻¹).val.mulVec ((p⁻¹).val.mulVec v)) := by
    rw [he, mul_inv_rev, mul_inv_rev]
    simp only [Units.val_mul, Matrix.mulVec_mulVec]
  rw [hmat]
  exact ((BlockDecomposition.ofComposition ν).mulVec_mem_coordinateFlag_iff
    (⟨q, hq⟩⁻¹) j _).trans (A.representative_inv_mem_coordinateFlag_iff j _)

/-- The original flag in the same coordinates consists of the cells in
its initial rows. -/
theorem row_parabolic_mem_coordinateFlag_iff (A : ParameterMatrix μ ν)
    (p : parabolic (F := F) μ) (i : Fin μ.length) (v : Fin n → F) :
    v ∈ (BlockDecomposition.ofComposition μ).coordinateFlag i ↔
      ∀ c : A.Cell, i < c.1 → (p.val⁻¹).val.mulVec v (A.rowEquiv c) = 0 := by
  rw [← (BlockDecomposition.ofComposition μ).mulVec_mem_coordinateFlag_iff p⁻¹]
  change (∀ x, i < μ.index x → _) ↔ _
  constructor
  · intro h c hc
    exact h (A.rowEquiv c) (by simpa only [A.rowEquiv_index] using hc)
  · intro h x hx
    obtain ⟨c, rfl⟩ := A.rowEquiv.surjective x
    exact h c (by simpa only [A.rowEquiv_index] using hx)

end ParameterMatrix

end FiniteGeneralLinear
