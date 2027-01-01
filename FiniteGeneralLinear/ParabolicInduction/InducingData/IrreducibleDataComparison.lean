module

public import FiniteGeneralLinear.ParabolicInduction.InducingData.IrreducibleInducingData
public import FiniteGeneralLinear.ParabolicInduction.Products.CoordinateChange
public import FiniteGeneralLinear.FiniteGroup.Characters.CharacterEquivalence

/-! # Comparing coordinate models with the same ordered inducing factors

Equality of the ordered words identifies the block sizes and the actual
irreducible characters. The remaining difference is a coordinate change,
implemented by its permutation matrix and translation of induced functions.

## References

- Carmon2023, §5.1, branching tables (5.1)–(5.2), and Lemmas 5.2–5.4
(cuspidal Speh and Steinberg
  induction).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.IrreducibleInducingData

variable {F K : Type*} [Field F] [Field K] {n : ℕ}

theorem induced_character_eq_of_word_eq (D E : IrreducibleInducingData F K n)
    (he : D.word = E.word) : Representation.character (V := D.Space) D.induced =
      Representation.character (V := E.Space) E.induced := by
  rcases D with ⟨⟨l, s, x⟩, hpos, χ⟩
  rcases E with ⟨⟨l', s', y⟩, hpos', χ'⟩
  have hlen : l = l' := by
    simpa only [word, List.length_ofFn] using congrArg List.length he
  subst l'
  change List.ofFn (fun i => (⟨s i, χ i⟩ : GeneralLinearIrreducible F K)) =
    List.ofFn (fun i => (⟨s' i, χ' i⟩ : GeneralLinearIrreducible F K)) at he
  have hf := List.ofFn_injective he
  have hs : s = s' := funext (fun i => congrArg Sigma.fst (congrFun hf i))
  subst s'
  have hc : χ = χ' := funext (fun i => eq_of_heq (Sigma.mk.inj (congrFun hf i)).2)
  subst χ'
  exact Representation.char_iso
    (BlockDecomposition.recoordinateInductionEquiv
      ({ length := l, size := s, coordinates := x } : BlockDecomposition n)
      y (externalTensorFamily (fun i => (χ i).representation)))

theorem inducedRep_character_eq_of_word_eq (D E : IrreducibleInducingData F K n)
    (he : D.word = E.word) : D.inducedRep.ρ.character = E.inducedRep.ρ.character :=
  induced_character_eq_of_word_eq D E he

variable [Finite F] [CharZero K]

/-- The actual products with the same ordered irreducible factors are equivalent. -/
def equivOfWordEq (D E : IrreducibleInducingData F K n) (he : D.word = E.word) :
    Representation.Equiv D.inducedRep.ρ E.inducedRep.ρ :=
  Classical.choice ((representation_equiv_iff_character_eq _ _).mpr
    (inducedRep_character_eq_of_word_eq D E he))

/-- The one-block induced-function model is equivalent to its original irreducible. -/
def singleRepEquiv (hn : 0 < n) (χ : IrreducibleCharacter K (GeneralLinear n F)) :
    Representation.Equiv χ.representation (single hn χ).inducedRep.ρ :=
  Classical.choice ((representation_equiv_iff_character_eq _ _).mpr
    ((IrreducibleCharacter.representation_character χ).trans (single_character hn χ).symm))

instance singleRep_irreducible (hn : 0 < n)
    (χ : IrreducibleCharacter K (GeneralLinear n F)) :
    Representation.IsIrreducible (single hn χ).inducedRep.ρ :=
  (irreducible_equiv_iff (singleRepEquiv hn χ)).mp inferInstance

end FiniteGeneralLinear.IrreducibleInducingData
