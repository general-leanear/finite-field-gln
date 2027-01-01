module

public import FiniteGeneralLinear.Modular.Determinant.ModularDeterminantSupport
public import FiniteGeneralLinear.Modular.CuspidalData.ModularCuspidalNormalization
public import FiniteGeneralLinear.ParabolicInduction.Support.DeterminantCoordinateTransport
public import FiniteGeneralLinear.FiniteGroup.Constituents.SubquotientIrreducible

/-!
# Detecting a rank-one character in the original cuspidal labels

If a selected cuspidal factor is a determinant character, its positive
degree must be one. Its original degree-labeled class therefore records
the matching rank-one character. The normalized-factor version transports
back to the original label before recording membership.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.ModularCuspidalData

variable {F k : Type*} [Field F] [Field k] {n : ℕ}
  (D : ModularCuspidalData F k n) (α : Fˣ →* kˣ)

/-- A cuspidal factor equivalent to a determinant character has degree
one and contributes that character to the original inducing labels. -/
theorem rankOne_mem_of_factor_equiv_determinant (i : Fin D.blocks.length)
    (e : (D.factor i).Equiv
      (characterRepresentation (determinantCharacter α (D.blocks.size i)))) :
    modularRankOneCharacterClass α ∈ D.classes := by
  have hc := (D.cuspidal i).of_equiv e
  have hs : D.blocks.size i = 1 := by
    have hle : D.blocks.size i ≤ 1 := by
      by_contra! h
      exact not_isCuspidal_determinantCharacter α h hc
    exact Nat.le_antisymm hle (D.positive i)
  have he : D.factors i = IrreducibleRepresentationClass.ofRepresentation
      (characterRepresentation (determinantCharacter α (D.blocks.size i))) := by
    rw [← IrreducibleRepresentationClass.ofRepresentation_representation (D.factors i)]
    exact (IrreducibleRepresentationClass.ofRepresentation_eq_iff _ _).mpr ⟨e⟩
  have hl : (⟨D.blocks.size i, D.factors i⟩ :
      Σ m, IrreducibleRepresentationClass k (GeneralLinear m F)) =
        modularRankOneCharacterClass α :=
    (congrArg (Sigma.mk (D.blocks.size i)) he).trans
      (congrArg (fun m =>
        (⟨m, IrreducibleRepresentationClass.ofRepresentation
          (characterRepresentation (determinantCharacter α m))⟩ :
            Σ m, IrreducibleRepresentationClass k (GeneralLinear m F))) hs)
  rw [← hl]
  change _ ∈ familyMultiset (fun j =>
    (⟨D.blocks.size j, D.factors j⟩ : Σ m, IrreducibleRepresentationClass k (GeneralLinear m F)))
  rw [familyMultiset, Multiset.mem_map]
  exact ⟨i, Finset.mem_univ_val i, rfl⟩

/-- A determinant equivalence on a normalized factor detects the
rank-one character in the original, unnormalized cuspidal labels. -/
theorem rankOne_mem_of_normalizedFactor_equiv_determinant (i : Fin D.composition.length)
    (e : (D.normalizedFactors i).Equiv
      (characterRepresentation (determinantCharacter α (D.composition.blocksFun i)))) :
    modularRankOneCharacterClass α ∈ D.classes :=
  D.rankOne_mem_of_factor_equiv_determinant α (D.blocks.normalization.label i)
    (determinantEquivOfDegreeTransport (D.blocks.normalization.size_eq i) _ α e)

/-- A determinant subquotient of one normalized irreducible cuspidal factor
records the corresponding rank-one label in the original inducing data.
Keeping this last irreducibility step separate avoids unfolding the maps
that produced the subquotient when the support comparison is assembled. -/
theorem rankOne_mem_of_normalizedFactor_determinant_subquotient
    (i : Fin D.composition.length)
    (h : IsSubquotient
      (characterRepresentation (determinantCharacter α (D.composition.blocksFun i)))
      (D.normalizedFactors i)) : modularRankOneCharacterClass α ∈ D.classes := by
  let : Representation.IsIrreducible (D.normalizedFactors i) :=
    (irreducible_comp_groupEquiv_iff (generalLinearCongr (D.blocks.normalization.size_eq i))
      (D.factor (D.blocks.normalization.label i))).mp inferInstance
  obtain ⟨e⟩ := h.nonempty_equiv_of_irreducible
  exact D.rankOne_mem_of_normalizedFactor_equiv_determinant α i e.symm

/-- A rank-one character among the original labels is represented by an
actual degree-one factor equivalent to its determinant representation. -/
theorem exists_factor_equiv_determinant_of_rankOne_mem
    (h : modularRankOneCharacterClass α ∈ D.classes) :
    ∃ i, D.blocks.size i = 1 ∧ Nonempty ((D.factor i).Equiv
      (characterRepresentation (determinantCharacter α (D.blocks.size i)))) := by
  change _ ∈ familyMultiset (fun i =>
    (⟨D.blocks.size i, D.factors i⟩ :
      Σ m, IrreducibleRepresentationClass k (GeneralLinear m F))) at h
  rw [familyMultiset, Multiset.mem_map] at h
  obtain ⟨i, _, hi⟩ := h
  have hs : D.blocks.size i = 1 := congrArg Sigma.fst hi
  let label : ℕ → (Σ m, IrreducibleRepresentationClass k (GeneralLinear m F)) :=
    fun m => ⟨m, IrreducibleRepresentationClass.ofRepresentation
      (characterRepresentation (determinantCharacter α m))⟩
  have he : (⟨D.blocks.size i, D.factors i⟩ :
      Σ m, IrreducibleRepresentationClass k (GeneralLinear m F)) = label (D.blocks.size i) :=
    hi.trans (congrArg label hs).symm
  have hc : D.factors i = IrreducibleRepresentationClass.ofRepresentation
      (characterRepresentation (determinantCharacter α (D.blocks.size i))) :=
    eq_of_heq (Sigma.mk.inj he).2
  refine ⟨i, hs, (IrreducibleRepresentationClass.ofRepresentation_eq_iff _ _).mp ?_⟩
  exact (IrreducibleRepresentationClass.ofRepresentation_representation (D.factors i)).trans hc

/-- Normalization retains an actual degree-one determinant factor for
each rank-one character in the original cuspidal labels. -/
theorem exists_normalizedFactor_equiv_determinant_of_rankOne_mem
    (h : modularRankOneCharacterClass α ∈ D.classes) :
    ∃ i, D.composition.blocksFun i = 1 ∧ Nonempty ((D.normalizedFactors i).Equiv
      (characterRepresentation (determinantCharacter α (D.composition.blocksFun i)))) := by
  obtain ⟨j, hj, ⟨e⟩⟩ := D.exists_factor_equiv_determinant_of_rankOne_mem α h
  obtain ⟨i, rfl⟩ := D.blocks.normalization.covers j (D.positive j)
  exact ⟨i, (D.blocks.normalization.size_eq i).trans hj,
    ⟨determinantEquivDegreeTransport (D.blocks.normalization.size_eq i) _ α e⟩⟩

end FiniteGeneralLinear.ModularCuspidalData
