module

public import FiniteGeneralLinear.Modular.Determinant.ModularUnitColumnSupport
public import FiniteGeneralLinear.FiniteGroup.TensorFamilies.TensorFamilyIrreducible

/-!
# Comparing rank-one labels of cuspidal inductions

Suppose a representation embeds in one cuspidal induction and has a nonzero
map to another. Every rank-one character in the target's cuspidal data then
occurs in the original source data. Normalize the target, locate its actual
degree-one factor, and apply the unit-column Mackey comparison. This is the
support implication needed after refining a determinant block in the
zero-form zeta multiplicity-one argument. It uses no semisimplicity.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.ModularCuspidalData

variable {F k X : Type*} [Field F] [Finite F] [Field k] [IsAlgClosed k]
  [AddCommGroup X] [Module k X] {n : ℕ}
  (D E : ModularCuspidalData F k n) (α : Fˣ →* kˣ)

/-- A rank-one factor of a cuspidal target induction belongs to the
specified source cuspidal data whenever there is a nonzero intertwiner
from a representation embedding in the source induction. -/
theorem rankOne_mem_of_induced_hom (hq : (Nat.card F : k) ≠ 0)
    (π : Representation k (GeneralLinear n F) X) (hπ : D.Embeds π)
    (T : π.IntertwiningMap E.induced) (hT : T ≠ 0)
    (hα : modularRankOneCharacterClass α ∈ E.classes) :
    modularRankOneCharacterClass α ∈ D.classes := by
  classical
  obtain ⟨j, hj, ⟨e⟩⟩ := E.exists_normalizedFactor_equiv_determinant_of_rankOne_mem α hα
  let : ∀ i, Representation.IsIrreducible (E.normalizedFactors i) := fun i =>
    (irreducible_comp_groupEquiv_iff (generalLinearCongr (E.blocks.normalization.size_eq i))
      (E.factor (E.blocks.normalization.label i))).mp inferInstance
  let : Representation.IsIrreducible (externalTensorFamily E.normalizedFactors) :=
    externalTensorFamily_irreducible E.normalizedFactors
  have hscalar (g : LeviGroup (F := F) E.composition) (hg : ∀ c, c ≠ j → g c = 1)
      (w) : externalTensorFamily E.normalizedFactors g w =
        (determinantCharacter α (E.composition.blocksFun j) (g j) : k) • w := by
    have heq : g = Pi.mulSingle j (g j) := by
      funext c
      by_cases hc : c = j
      · subst c
        simp
      · simp [hc, hg c hc]
    rw [heq]
    simp only [Pi.mulSingle_eq_same]
    apply externalTensorFamily_single_eq_smul
    intro x
    apply e.toLinearEquiv.injective
    exact (Representation.IntertwiningMap.isIntertwining _ _
      e.toIntertwiningMap (g j) x).trans
      (map_smul e.toLinearEquiv _ _).symm
  let T' := E.normalizedEquiv.toIntertwiningMap.comp T
  have hT' : T' ≠ 0 := by
    intro hz
    apply hT
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    apply E.normalizedEquiv.toLinearEquiv.injective
    exact (DFunLike.congr_fun hz x).trans (map_zero E.normalizedEquiv.toLinearEquiv).symm
  exact D.rankOne_mem_of_unit_column_induction_hom E.composition
    (externalTensorFamily E.normalizedFactors) j hj α hscalar hq π hπ T' hT'

end FiniteGeneralLinear.ModularCuspidalData
