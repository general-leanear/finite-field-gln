module

public import FiniteGeneralLinear.ParabolicInduction.Mackey.UnsplitRows

/-!
# Prescribed row actions in an unsplit Bruhat intersection

The diagonal-cell section realizes every row Levi action when each row
has a single nonempty cell. Transporting this section through an arbitrary
Bruhat factorization retains the prescribed row action and fixes any column
whose contributing rows are fixed. The final statement uses the original
ordered block labels rather than their normalized composition.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F : Type*} [Field F] {n : ℕ} {μ ν : Composition n}

/-- Prescribed row Levi actions lift through every representative of an
unsplit Bruhat cell, with simultaneous control of the fixed columns. -/
theorem exists_levi_lift_of_unsplit_bruhat
    (A : ParameterMatrix μ ν) (hA : ∀ i, ∃! j, 0 < A i j)
    (g : GeneralLinear n F)
    (hg : g ∈ DoubleCoset.doubleCoset A.representative
      (parabolic (F := F) μ) (parabolic (F := F) ν)) (r : LeviGroup (F := F) μ) :
    ∃ u : parabolic (F := F) μ, ∃ v : parabolic (F := F) ν,
      g⁻¹ * u.val * g = v.val ∧ leviProjection μ u = r ∧
      ∀ j, (∀ i, 0 < A i j → r i = 1) → leviProjection ν v j = 1 := by
  obtain ⟨p, hp, q, hq, he⟩ := DoubleCoset.mem_doubleCoset.mp hg
  let p' : parabolic (F := F) μ := ⟨p, hp⟩
  let q' : parabolic (F := F) ν := ⟨q, hq⟩
  let r' := (leviProjection μ p')⁻¹ * r * leviProjection μ p'
  obtain ⟨t, htrow, htcol⟩ := A.exists_rowLevi_lift_of_unsplit hA r'
  let u := p' * A.rowInclusion t * p'⁻¹
  let v := q'⁻¹ * A.columnInclusion t * q'
  refine ⟨u, v, ?_, ?_, ?_⟩
  · change g⁻¹ * (p * t.val * p⁻¹) * g =
      q⁻¹ * (A.representative⁻¹ * t.val * A.representative) * q
    rw [he]
    group
  · change leviProjection μ (p' * A.rowInclusion t * p'⁻¹) = r
    rw [map_mul, map_mul, map_inv, show leviProjection μ (A.rowInclusion t) = r' from htrow]
    dsimp only [r']
    group
  · intro j hr
    have hcol : leviProjection ν (A.columnInclusion t) j = 1 := by
      apply htcol j
      intro i hi
      change (leviProjection μ p' i)⁻¹ * r i * leviProjection μ p' i = 1
      rw [hr i hi, mul_one, inv_mul_cancel]
    change leviProjection ν (q'⁻¹ * A.columnInclusion t * q') j = 1
    simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, hcol,
      mul_one, inv_mul_cancel]

/-- The row lift in arbitrary original block coordinates. Columns retain
their standard coordinates, and fixed-row hypotheses use the original
labels of the normalized positive blocks. -/
theorem BlockDecomposition.exists_projection_lift_of_unsplit_bruhat
    (D : BlockDecomposition n) (A : ParameterMatrix D.normalization.composition ν)
    (hA : ∀ i, ∃! j, 0 < A i j) (g : GeneralLinear n F)
    (hg : (permutationMatrix (F := F) D.normalization.permutation)⁻¹ * g ∈
      DoubleCoset.doubleCoset A.representative
        (FiniteGeneralLinear.parabolic (F := F) D.normalization.composition)
        (FiniteGeneralLinear.parabolic (F := F) ν)) (r : D.Levi (F := F)) :
    ∃ u : D.parabolic (F := F), ∃ v : FiniteGeneralLinear.parabolic (F := F) ν,
      g⁻¹ * u.val * g = v.val ∧ D.projection u = r ∧
      ∀ j, (∀ i, 0 < A i j → r (D.normalization.label i) = 1) →
        leviProjection ν v j = 1 := by
  let N := D.normalization
  let w := permutationMatrix (F := F) N.permutation
  let r' := N.leviEquiv.symm r
  obtain ⟨a, v, hav, ha, hv⟩ :=
    exists_levi_lift_of_unsplit_bruhat A hA (w⁻¹ * g) hg r'
  refine ⟨N.parabolicEquiv a, v, ?_, ?_, ?_⟩
  · change g⁻¹ * (w * a.val * w⁻¹) * g = v.val
    calc
      _ = (w⁻¹ * g)⁻¹ * a.val * (w⁻¹ * g) := by group
      _ = v.val := hav
  · rw [N.projection_parabolicEquiv, ha]
    exact N.leviEquiv.apply_symm_apply r
  · intro j hr
    apply hv j
    intro i hi
    apply (generalLinearCongr (N.size_eq i)).injective
    rw [map_one, ← N.leviEquiv_apply]
    change N.leviEquiv (N.leviEquiv.symm r) (N.label i) = 1
    rw [N.leviEquiv.apply_symm_apply]
    exact hr i hi

end FiniteGeneralLinear
