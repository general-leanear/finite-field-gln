module

public import FiniteGeneralLinear.Modular.Determinant.ModularUnitColumnLabels
public import FiniteGeneralLinear.Modular.Jacquet.ModularCuspidalIntersections
public import FiniteGeneralLinear.FiniteGroup.Mackey.CoinductionMackeyJacquetFixed
public import FiniteGeneralLinear.FiniteGroup.Constituents.SubquotientJacquet
public import FiniteGeneralLinear.Modular.Jacquet.ModularParabolicAdjunction

/-!
# Unit-column Jacquet constituents detect the original cuspidal support

Select a Mackey cell carrying an irreducible Jacquet constituent. The same
cell has a nonzero vector fixed by its unipotent intersection, so cuspidality
forces all original rows to be unsplit. The unit-column character comparison
then records the determinant character in the original cuspidal labels.

The embedding version keeps the specified original cuspidal data throughout.
Neither statement assumes orbit vanishing or semisimplicity.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.ModularCuspidalData

variable {F k W : Type*} [Field F] [Finite F] [Field k]
  [AddCommGroup W] [Module k W] {n : ℕ}
  (D : ModularCuspidalData F k n) (ν : Composition n)
  (δ : Representation k (LeviGroup (F := F) ν) W) [Representation.IsIrreducible δ]
  (j : Fin ν.length) (hj : ν.blocksFun j = 1) (α : Fˣ →* kˣ)
  (hδ : ∀ g : LeviGroup (F := F) ν, (∀ c, c ≠ j → g c = 1) →
    ∀ w, δ g w = (determinantCharacter α (ν.blocksFun j) (g j) : k) • w)

include hj hδ in
/-- An irreducible Jacquet subquotient with a determinant character on a
unit column forces that character into the original cuspidal data. -/
theorem rankOne_mem_of_unit_column_jacquet_subquotient
    (hsub : IsSubquotient δ (coindJacquetRepresentation
      (parabolic (F := F) D.composition).subtype (parabolic ν) (leviProjection ν)
      (leviProjection_surjective ν)
      ((externalTensorFamily D.normalizedFactors).comp (leviProjection D.composition)))) :
    modularRankOneCharacterClass α ∈ D.classes := by
  let : Nontrivial W := irreducible_nontrivial δ
  obtain ⟨q, hq⟩ := irreducible_subquotient_coindJacquet_named_piece
    (parabolic (F := F) D.composition).subtype (parabolic ν) (leviProjection ν)
    (leviProjection_surjective ν)
    ((externalTensorFamily D.normalizedFactors).comp (leviProjection D.composition)) δ hsub
  obtain ⟨v, hv, hfix⟩ := coindJacquetPiece_subquotient_has_mackey_fixed
    (parabolic (F := F) D.composition).subtype
    (parabolic ν) (leviProjection ν) (leviProjection_surjective ν)
    ((externalTensorFamily D.normalizedFactors).comp (leviProjection D.composition)) q
    Subtype.val_injective δ hq
  obtain ⟨A, hA, hunsplit⟩ := exists_unsplit_bruhat_table_of_cuspidal_fixed
    D.composition ν D.normalizedFactors D.normalized_cuspidal q.out v hv hfix
  have heq : DoubleCoset.mk (parabolic (F := F) D.composition).subtype.range
      (parabolic ν) A.representative = q := by
    apply Eq.trans ?_ (DoubleCoset.out_eq' q)
    apply DoubleCoset.eq.mpr
    obtain ⟨a, ha, b, hb, he⟩ := DoubleCoset.mem_doubleCoset.mp hA
    exact ⟨a, ⟨⟨a, ha⟩, rfl⟩, b, hb, he⟩
  apply D.rankOne_mem_of_unit_column_cell A hunsplit δ j hj α hδ
  rw [heq]
  exact hq

variable {X : Type*} [AddCommGroup X] [Module k X]

include hj hδ in
/-- The unit-column comparison for the Jacquet module of a representation
embedding in the specified original cuspidal induction. -/
theorem rankOne_mem_of_unit_column_jacquet_of_embedding
    (π : Representation k (GeneralLinear n F) X) (hπ : D.Embeds π)
    (hsub : IsSubquotient δ (surjectiveJacquet (leviProjection ν)
      (leviProjection_surjective ν) (π.comp (parabolic ν).subtype))) :
    modularRankOneCharacterClass α ∈ D.classes := by
  let : AddCommGroup (Representation.coindV (parabolic (F := F) D.composition).subtype
      ((externalTensorFamily D.normalizedFactors).comp (leviProjection D.composition))) :=
    Module.addCommMonoidToAddCommGroup k
  have hI : IsSubrepresentation π (parabolicProduct D.composition D.normalizedFactors) :=
    hπ.trans (IsSubrepresentation.of_equiv D.normalizedEquiv)
  apply D.rankOne_mem_of_unit_column_jacquet_subquotient ν δ j hj α hδ
  exact coindJacquet_subquotient_of_subrepresentation
    (parabolic (F := F) D.composition).subtype (parabolic ν)
    (leviProjection ν) (leviProjection_surjective ν)
    ((externalTensorFamily D.normalizedFactors).comp (leviProjection D.composition)) π δ hI hsub

include hj hδ in
/-- A nonzero intertwiner to parabolic induction of an irreducible Levi
representation with a specified unit-column determinant character forces
that character into any given cuspidal embedding datum of its source. -/
theorem rankOne_mem_of_unit_column_induction_hom
    (hq : (Nat.card F : k) ≠ 0) (π : Representation k (GeneralLinear n F) X)
    (hπ : D.Embeds π) (T : π.IntertwiningMap (parabolicInduction ν δ)) (hT : T ≠ 0) :
    modularRankOneCharacterClass α ∈ D.classes := by
  let p := leviProjection (F := F) ν
  let hp := leviProjection_surjective (F := F) ν
  let : Fintype p.ker := Fintype.ofFinite _
  have hc : (Fintype.card p.ker : k) ≠ 0 := by
    rw [← Nat.card_eq_fintype_card]
    exact (BlockDecomposition.ofComposition ν).unipotent_card_ne_zero hq
  let e := (coindHomEquiv (parabolic (F := F) ν).subtype π (δ.comp p)).trans
    (surjectiveJacquetAdjunction p hp hc (π.comp (parabolic ν).subtype) δ)
  have he : e T ≠ 0 := by
    intro hz
    exact hT ((LinearEquiv.map_eq_zero_iff e).mp hz)
  have hs : Function.Surjective (e T) :=
    (Representation.IsIrreducible.surjective_or_eq_zero (e T)).resolve_right he
  exact D.rankOne_mem_of_unit_column_jacquet_of_embedding ν δ j hj α hδ π hπ
    (IsSubquotient.of_surjective (e T) hs)

end FiniteGeneralLinear.ModularCuspidalData
