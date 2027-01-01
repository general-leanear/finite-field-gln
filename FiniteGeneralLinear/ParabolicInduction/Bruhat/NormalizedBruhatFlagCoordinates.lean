module

public import FiniteGeneralLinear.ParabolicInduction.Bruhat.BruhatFlagCoordinates

/-!
# Bruhat flag coordinates with the original block labels

Empty intersection layers are retained in the geometric flag, whereas
Bruhat tables use its positive normalization. The normalization permutations
translate between these descriptions. After a row-parabolic change, both
flags are described by the original row and column labels of each table
cell, including cuts at empty original blocks.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F : Type*} [Field F] {n : ℕ}

/-- Normalized coordinates retain membership in every original flag
stage, including stages whose block is empty. -/
theorem BlockDecomposition.Normalization.permutation_mulVec_mem_coordinateFlag_iff
    {D : BlockDecomposition n} (N : D.Normalization) (i : Fin D.length) (v : Fin n → F) :
    (permutationMatrix (F := F) N.permutation).val.mulVec v ∈ D.coordinateFlag i ↔
      ∀ x, i < N.label (N.composition.index x) → v x = 0 := by
  rw [permutationMatrix_mulVec]
  change (∀ x, i < D.index x → v (N.permutation.symm x) = 0) ↔ _
  constructor
  · intro h x hx
    have he := h (N.permutation x) (by rwa [N.index_permutation])
    simpa only [Equiv.symm_apply_apply] using he
  · intro h x hx
    obtain ⟨x, rfl⟩ := N.permutation.surjective x
    rw [N.permutation.symm_apply_apply]
    exact h x (by rwa [N.index_permutation] at hx)

namespace ParameterMatrix

/-- The conjugated column flag, with its original labels and any empty
layers, is a coordinate condition on the table columns. -/
theorem normalized_representative_mem_coordinateFlag_iff
    {μ : Composition n} (T : BlockDecomposition n)
    (A : ParameterMatrix μ T.normalization.composition)
    (j : Fin T.length) (v : Fin n → F) :
    (permutationMatrix (F := F) T.normalization.permutation).val.mulVec
        ((A.representative⁻¹).val.mulVec v) ∈ T.coordinateFlag j ↔
      ∀ c : A.Cell, j < T.normalization.label c.2.1 → v (A.rowEquiv c) = 0 := by
  rw [T.normalization.permutation_mulVec_mem_coordinateFlag_iff]
  constructor
  · intro h c hc
    have he := h (A.columnEquiv c) (by simpa only [A.columnEquiv_index] using hc)
    rwa [A.representative_inv_mulVec_column] at he
  · intro h x hx
    obtain ⟨c, rfl⟩ := A.columnEquiv.surjective x
    rw [A.representative_inv_mulVec_column]
    exact h c (by simpa only [A.columnEquiv_index] using hx)

/-- The row-parabolic coordinate change preserves the original row flag,
with normalized cells indexed by their original block labels. -/
theorem normalized_row_parabolic_mem_coordinateFlag_iff
    (D : BlockDecomposition n) {ν : Composition n}
    (A : ParameterMatrix D.normalization.composition ν)
    (p : parabolic (F := F) D.normalization.composition)
    (i : Fin D.length) (v : Fin n → F) :
    v ∈ D.coordinateFlag i ↔
      ∀ c : A.Cell, i < D.normalization.label c.1 →
        ((permutationMatrix D.normalization.permutation * p.val)⁻¹).val.mulVec v
          (A.rowEquiv c) = 0 := by
  let N := D.normalization
  let w := permutationMatrix (F := F) N.permutation
  let z := ((w * p.val)⁻¹).val.mulVec v
  have he : (N.parabolicEquiv p⁻¹).val = w * (w * p.val)⁻¹ := by
    change w * p.val⁻¹ * w⁻¹ = w * (w * p.val)⁻¹
    group
  have hv : (N.parabolicEquiv p⁻¹).val.val.mulVec v = w.val.mulVec z := by
    rw [he]
    exact (Matrix.mulVec_mulVec v w.val ((w * p.val)⁻¹).val).symm
  rw [← D.mulVec_mem_coordinateFlag_iff (N.parabolicEquiv p⁻¹) i v, hv,
    N.permutation_mulVec_mem_coordinateFlag_iff]
  constructor
  · intro h c hc
    exact h (A.rowEquiv c) (by simpa only [N, A.rowEquiv_index] using hc)
  · intro h x hx
    obtain ⟨c, rfl⟩ := A.rowEquiv.surjective x
    exact h c (by simpa only [N, A.rowEquiv_index] using hx)

/-- An actual relative-position matrix admits simultaneous cell
coordinates for both original block flags. The coordinate change uses
the row-parabolic factor of its Bruhat decomposition. -/
theorem exists_normalized_row_parabolic_flag_coordinates
    (D T : BlockDecomposition n)
    (A : ParameterMatrix D.normalization.composition T.normalization.composition)
    (g : GeneralLinear n F)
    (hg : (permutationMatrix (F := F) D.normalization.permutation)⁻¹ * g *
        permutationMatrix T.normalization.permutation ∈
      DoubleCoset.doubleCoset A.representative
        (parabolic (F := F) D.normalization.composition)
        (parabolic (F := F) T.normalization.composition)) :
    ∃ p : parabolic (F := F) D.normalization.composition,
      ∀ (j : Fin T.length) (v : Fin n → F),
        (g⁻¹).val.mulVec v ∈ T.coordinateFlag j ↔
          ∀ c : A.Cell, j < T.normalization.label c.2.1 →
            ((permutationMatrix D.normalization.permutation * p.val)⁻¹).val.mulVec v
              (A.rowEquiv c) = 0 := by
  let wD := permutationMatrix (F := F) D.normalization.permutation
  let wT := permutationMatrix (F := F) T.normalization.permutation
  obtain ⟨p, hp, q, hq, he⟩ := DoubleCoset.mem_doubleCoset.mp hg
  let q' : parabolic (F := F) T.normalization.composition := ⟨q, hq⟩
  have hg' : g = wD * p * A.representative * q * wT⁻¹ := by
    have he' : wD⁻¹ * g * wT = p * A.representative * q := he
    calc
      g = wD * (wD⁻¹ * g * wT) * wT⁻¹ := by group
      _ = wD * p * A.representative * q * wT⁻¹ := by rw [he']; group
  refine ⟨⟨p, hp⟩, ?_⟩
  intro j v
  let z := ((wD * p)⁻¹).val.mulVec v
  have hmat : g⁻¹ = (T.normalization.parabolicEquiv q'⁻¹).val *
      wT * A.representative⁻¹ * (wD * p)⁻¹ := by
    rw [hg']
    change (wD * p * A.representative * q * wT⁻¹)⁻¹ =
      (wT * q⁻¹ * wT⁻¹) * wT * A.representative⁻¹ * (wD * p)⁻¹
    group
  have hv : (g⁻¹).val.mulVec v =
      (T.normalization.parabolicEquiv q'⁻¹).val.val.mulVec
        (wT.val.mulVec ((A.representative⁻¹).val.mulVec z)) := by
    rw [hmat]
    simp only [z, Units.val_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hv]
  exact (T.mulVec_mem_coordinateFlag_iff (T.normalization.parabolicEquiv q'⁻¹) j _).trans
    (A.normalized_representative_mem_coordinateFlag_iff T j z)

end ParameterMatrix

end FiniteGeneralLinear
