module

public import FiniteGeneralLinear.Modular.Determinant.ModularUnitColumnCharacter
public import FiniteGeneralLinear.Modular.Determinant.ModularDeterminantFactor

/-!
# Cuspidal labels detected by a unit Mackey column

The abstract unit-column calculation supplies a determinant subquotient
in an actual normalized cuspidal factor. Its irreducibility then identifies
the original rank-one label. This specialization is kept separate from
the coinduction and tensor equivalences used to obtain the subquotient.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.ModularCuspidalData

variable {F k W : Type*} [Field F] [Finite F] [Field k]
  [AddCommGroup W] [Module k W] [Nontrivial W]
  {n : ℕ} (D : ModularCuspidalData F k n) {ν : Composition n}
  (A : ParameterMatrix D.composition ν) (hA : ∀ i, ∃! j, 0 < A i j)
  (δ : Representation k (LeviGroup (F := F) ν) W)
  (j : Fin ν.length) (hj : ν.blocksFun j = 1) (α : Fˣ →* kˣ)
  (hδ : ∀ g : LeviGroup (F := F) ν, (∀ c, c ≠ j → g c = 1) →
    ∀ w, δ g w = (determinantCharacter α (ν.blocksFun j) (g j) : k) • w)

include hA hj hδ in
/-- A determinant character on a unit column of a surviving cuspidal
Mackey cell belongs to the original cuspidal data, with its actual label. -/
theorem rankOne_mem_of_unit_column_cell
    (hsub : IsSubquotient δ (coindJacquetPieceRepresentation
        (parabolic (F := F) D.composition).subtype
        (parabolic ν) (leviProjection ν) (leviProjection_surjective ν)
        ((externalTensorFamily D.normalizedFactors).comp (leviProjection D.composition))
        (DoubleCoset.mk (parabolic (F := F) D.composition).subtype.range
          (parabolic ν) A.representative))) :
    modularRankOneCharacterClass α ∈ D.classes := by
  exact A.unit_column_cell_implies hA δ j hj α hδ D.normalizedFactors
    (modularRankOneCharacterClass α ∈ D.classes)
    (D.rankOne_mem_of_normalizedFactor_determinant_subquotient α) hsub

end FiniteGeneralLinear.ModularCuspidalData
