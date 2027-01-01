module

public import FiniteGeneralLinear.ParabolicInduction.Mackey.MatchingCellGroups
public import FiniteGeneralLinear.FiniteGroup.Mackey.CoinductionMackeyJacquetEvaluation

/-!
# Constituents on matching Bruhat cells in arbitrary characteristic

For a matching parameter matrix the common cell Levi maps isomorphically
onto both parabolic Levis. The right stabilizer of the canonical Bruhat
representative therefore covers the column Levi. Evaluation injects its
Jacquet Mackey piece into the inducing data, after restricting to this
stabilizer. Restricting further to the diagonal-cell section and identifying
it with the row Levi retains each constituent as a subquotient of the
original row representation. All maps are the existing concrete block maps.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.ParameterMatrix

variable {F k : Type*} [Field F] [Field k] {n : ℕ} {μ ν : Composition n}

/-- A table whose row and column margins are all one is a matching. -/
theorem isMatching_of_unit_margins (A : ParameterMatrix μ ν)
    (hμ : ∀ i, μ.blocksFun i = 1) (hν : ∀ j, ν.blocksFun j = 1) : A.IsMatching := by
  have hunique {r : ℕ} (f : Fin r → ℕ) (h : ∑ i, f i = 1) :
      ∃! i, 0 < f i := by
    classical
    obtain ⟨i, _, hi⟩ := Finset.sum_pos_iff.mp (show 0 < ∑ i, f i by omega)
    refine ⟨i, hi, ?_⟩
    intro j hj
    by_contra hji
    have hle := Finset.sum_le_sum_of_subset (f := f) (Finset.subset_univ {i, j})
    rw [Finset.sum_pair (Ne.symm hji), h] at hle
    omega
  exact ⟨fun i => hunique (A i) ((A.row_sum i).trans (hμ i)),
    fun j => hunique (fun i : Fin μ.length => A i j) ((A.col_sum j).trans (hν j))⟩

/-- The concrete intersection, in the right-stabilizer coordinates of
coinduction Mackey theory. -/
def toCoindStabilizer (A : ParameterMatrix μ ν) : A.intersection (F := F) →*
    coindOrbitRightStabilizer (parabolic (F := F) μ).subtype (parabolic ν) A.representative :=
  A.columnInclusion.codRestrict _ (fun g => by
    change A.representative * (A.representative⁻¹ * g.val * A.representative) *
      A.representative⁻¹ ∈ (parabolic (F := F) μ).subtype.range
    refine ⟨A.rowInclusion g, ?_⟩
    change g.val = _
    group)

/-- Transport back to the source recovers the original row inclusion. -/
theorem toCoindStabilizer_source (A : ParameterMatrix μ ν) (g : A.intersection (F := F)) :
    coindOrbitStabilizerToSource (parabolic (F := F) μ).subtype Subtype.val_injective
      (parabolic ν) A.representative (A.toCoindStabilizer g) = A.rowInclusion g := by
  apply Subtype.ext
  have h := coindOrbitStabilizerToSource_apply (parabolic (F := F) μ).subtype
    Subtype.val_injective (parabolic ν) A.representative (A.toCoindStabilizer g)
  exact h.trans (by
    change A.representative * (A.representative⁻¹ * g.val * A.representative) *
      A.representative⁻¹ = g.val
    group)

namespace IsMatching

variable {A : ParameterMatrix μ ν} (hA : A.IsMatching)

/-- On a matching cell, the diagonal section projects to the existing
isomorphism from the cell groups to the row Levi. -/
theorem rowLevi_cellSection (d : ∀ i j, GeneralLinear (A i j) F) :
    A.rowLevi (A.cellSection d) = hA.rowGroupEquiv d := by
  funext i
  exact congrArg (fun p => (p i).val) (A.rowQuotient_cellSection d)

/-- The column projection on the diagonal section is the analogous
isomorphism for the transposed matching. -/
theorem columnLevi_cellSection (d : ∀ i j, GeneralLinear (A i j) F) :
    A.columnLevi (A.cellSection d) = hA.transpose.rowGroupEquiv (A.cellSwap d) := by
  funext j
  exact congrArg (fun p => (p j).val) (A.columnQuotient_cellSection d)

include hA in
/-- The stabilizer of a matching Bruhat representative maps onto the
entire column Levi. -/
theorem coindStabilizer_levi_surjective : Function.Surjective
    ((leviProjection (F := F) ν).comp
      (coindOrbitRightStabilizer (parabolic (F := F) μ).subtype
        (parabolic ν) A.representative).subtype) := by
  intro l
  obtain ⟨d, hd⟩ := hA.transpose.rowGroupEquiv.surjective l
  refine ⟨A.toCoindStabilizer (A.cellSection (A.cellSwap.symm d)), ?_⟩
  change A.columnLevi (A.cellSection (A.cellSwap.symm d)) = l
  rw [hA.columnLevi_cellSection]
  exact hd

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- A subquotient of a matching Jacquet cell is a subquotient of its
original row inducing representation after the concrete column-to-row
identification. -/
theorem subquotient_row_inducing
    (τ : Representation k (LeviGroup (F := F) μ) V)
    (α : Representation k (LeviGroup (F := F) ν) W)
    (hα : letI : AddCommGroup (coindJacquetSpace (parabolic (F := F) μ).subtype
        (parabolic ν) (leviProjection ν) (τ.comp (leviProjection μ))) :=
          Module.addCommMonoidToAddCommGroup k
      IsSubquotient α (coindOrbitJacquetProjection (parabolic (F := F) μ).subtype
        (parabolic ν) (leviProjection ν) (leviProjection_surjective ν)
        (τ.comp (leviProjection μ))
        (DoubleCoset.mk (parabolic (F := F) μ).subtype.range
          (parabolic ν) A.representative)).range.toRepresentation) :
    IsSubquotient
      (α.comp ((A.columnLevi.comp A.cellSection).comp hA.rowGroupEquiv.symm.toMonoidHom)) τ := by
  have hsub := coindOrbitJacquet_subquotient_inducing_of_surjective
    (parabolic (F := F) μ).subtype Subtype.val_injective (parabolic ν)
    (leviProjection ν) (leviProjection_surjective ν) (τ.comp (leviProjection μ))
    A.representative hA.coindStabilizer_levi_surjective α hα
  have ht := hsub.comp
    ((A.toCoindStabilizer.comp A.cellSection).comp hA.rowGroupEquiv.symm.toMonoidHom)
  have he : ((τ.comp (leviProjection μ)).comp
      (coindOrbitStabilizerToSource (parabolic (F := F) μ).subtype Subtype.val_injective
        (parabolic ν) A.representative)).comp
          ((A.toCoindStabilizer.comp A.cellSection).comp
            hA.rowGroupEquiv.symm.toMonoidHom) = τ := by
    ext g v
    change τ (leviProjection μ (coindOrbitStabilizerToSource
      (parabolic (F := F) μ).subtype Subtype.val_injective (parabolic ν) A.representative
        (A.toCoindStabilizer (A.cellSection (hA.rowGroupEquiv.symm g))))) v = τ g v
    rw [A.toCoindStabilizer_source]
    change τ (A.rowLevi (A.cellSection (hA.rowGroupEquiv.symm g))) v = τ g v
    rw [hA.rowLevi_cellSection, MulEquiv.apply_symm_apply]
  rw [he] at ht
  exact ht

end IsMatching

end FiniteGeneralLinear.ParameterMatrix
