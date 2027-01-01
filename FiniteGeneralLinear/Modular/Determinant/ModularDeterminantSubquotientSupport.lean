module

public import FiniteGeneralLinear.Modular.Jacquet.ModularCuspidalBorel
public import FiniteGeneralLinear.Modular.Determinant.ModularDeterminantCells
public import FiniteGeneralLinear.Modular.Determinant.ModularDeterminantSupport
public import FiniteGeneralLinear.FiniteGroup.Constituents.SubquotientIrreducible

/-!
# Cuspidal inducing labels of a determinant subquotient

In nondefining characteristic a determinant subquotient of a cuspidal
induction first forces all inducing blocks to have degree one. The
complete-flag Jacquet argument then retains its determinant character on
the inducing Levi. The inducing tensor is irreducible, so this nonzero
subquotient is equivalent to it. Inducing that equivalence exhibits an
actual embedding of the determinant representation in the original
cuspidal induction.

The existing determinant embedding theorem now identifies all original
cuspidal labels. This proves the character comparison for determinant
subquotients without asserting uniqueness of arbitrary modular cuspidal
support or using ordinary characters to identify modular representations.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.ModularCuspidalData

variable {F k : Type*} [Field F] [Finite F] [Field k] [IsAlgClosed k] {n : ℕ}
  (D : ModularCuspidalData F k n) (hq : (Nat.card F : k) ≠ 0) (α : Fˣ →* kˣ)

include hq

/-- For determinant characters, cuspidal subquotient data in nondefining
characteristic also give an actual embedding in the same induction. -/
theorem embeds_determinant_of_supports
    (hD : D.Supports (characterRepresentation (determinantCharacter α n))) :
    D.Embeds (characterRepresentation (determinantCharacter α n)) := by
  have hs := D.size_eq_one_of_determinant_subquotient hq α hD
  have hμ (i : Fin D.composition.length) : D.composition.blocksFun i = 1 :=
    (D.blocks.normalization.size_eq i).trans (hs (D.blocks.normalization.label i))
  have hnorm : IsSubquotient (characterRepresentation (determinantCharacter α n))
      (parabolicProduct D.composition D.normalizedFactors) :=
    hD.trans (IsSubrepresentation.of_equiv D.normalizedEquiv).isSubquotient
  have hLevi := determinantLevi_subquotient_of_completeFlagInduction D.composition hμ
    (externalTensorFamily D.normalizedFactors) hq α hnorm
  let : Representation.IsIrreducible (externalTensorFamily D.factor) :=
    externalTensorFamily_irreducible D.factor
  have hirr := (irreducible_comp_groupEquiv_iff D.blocks.normalization.leviEquiv
    (externalTensorFamily D.factor)).mp inferInstance
  let : Representation.IsIrreducible (externalTensorFamily D.normalizedFactors) :=
    (irreducible_equiv_iff D.normalizedTensorEquiv).mp hirr
  obtain ⟨e⟩ := hLevi.nonempty_equiv_of_irreducible
  have hInd := ((IsSubrepresentation.of_equiv e).comp
    (leviProjection D.composition)).coind (parabolic (F := F) D.composition).subtype
  have hstd : IsSubrepresentation (characterRepresentation (determinantCharacter α n))
      (parabolicProduct D.composition D.normalizedFactors) :=
    (determinant_isSubrepresentation_levi_induction
      (BlockDecomposition.ofComposition D.composition) α).trans hInd
  exact hstd.trans (IsSubrepresentation.of_equiv D.normalizedEquiv.symm)

/-- Every cuspidal factor of inducing data for a determinant subquotient
is its corresponding determinant character. -/
theorem factor_equiv_determinant_of_subquotient
    (hD : D.Supports (characterRepresentation (determinantCharacter α n)))
    (i : Fin D.blocks.length) :
    Nonempty ((D.factor i).Equiv
      (characterRepresentation (determinantCharacter α (D.blocks.size i)))) :=
  D.factor_equiv_determinant_of_embedding α (D.embeds_determinant_of_supports hq α hD) i

/-- Cuspidal inducing data of a determinant subquotient consist exactly
of copies of the matching degree-one character, in nondefining characteristic. -/
theorem classes_eq_rankOne_of_determinant_subquotient
    (hD : D.Supports (characterRepresentation (determinantCharacter α n))) :
    D.classes = (rankOneDeterminantData n α).classes :=
  D.classes_eq_rankOne_of_determinant_embedding α (D.embeds_determinant_of_supports hq α hD)

/-- A positive-degree determinant subquotient forces the matching
degree-one character in the original cuspidal inducing data. -/
theorem rankOne_mem_of_determinant_subquotient
    (hD : D.Supports (characterRepresentation (determinantCharacter α n))) (hn : 0 < n) :
    modularRankOneCharacterClass α ∈ D.classes :=
  D.rankOne_mem_of_determinant_embedding α (D.embeds_determinant_of_supports hq α hD) hn

end FiniteGeneralLinear.ModularCuspidalData
