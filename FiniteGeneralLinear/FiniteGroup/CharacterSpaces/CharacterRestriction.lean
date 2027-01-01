module

public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterConstituents
public import FiniteGeneralLinear.FiniteGroup.Characters.CharacterEquivalence

/-! # Character multiplicities under arbitrary restriction homomorphisms

Restriction need not be to a subgroup: the formulas apply to any group
homomorphism. This is useful for the product of unipotent groups inside a Levi.

## References

- Related restriction and reciprocity: Carmon2023, §2.1, Theorem 2.5
(Frobenius reciprocity) and
  Theorems 2.6–2.7 (Mackey theory); Moshe2008, Chapter 6, restriction to mirabolic subgroups.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G H V W : Type*} [Field k] [CharZero k] [Group G] [Finite G]
  [Group H] [Finite H] [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Module.Finite k W]
  (φ : H →* G) (ρ : Representation k G V) (χ : Character k H)

omit [Finite G] [Module.Finite k V] in
theorem finrank_characterSpace_coind_hom :
    Module.finrank k (ρ.IntertwiningMap (Representation.coind φ (characterRepresentation χ))) =
      Module.finrank k (characterSpace (ρ.comp φ) χ) := by
  rw [(coindHomEquiv φ ρ (characterRepresentation χ)).finrank_eq]
  exact finrank_characterFunctionals _ _

theorem finrank_characterSpace_character_congr (σ : Representation k G W)
    (he : ρ.character = σ.character) :
    Module.finrank k (characterSpace (ρ.comp φ) χ) =
      Module.finrank k (characterSpace (σ.comp φ) χ) := by
  rw [← finrank_characterSpace_coind_hom, ← finrank_characterSpace_coind_hom]
  exact finrank_intertwining_character_congr_left _ ρ σ he

variable [IsAlgClosed k]

theorem finrank_characterSpace_restriction_eq_sum :
    Module.finrank k (characterSpace (ρ.comp φ) χ) =
      ∑ η : IrreducibleCharacter k G,
        multiplicity η ρ * Module.finrank k (characterSpace (η.representation.comp φ) χ) := by
  rw [← finrank_characterSpace_coind_hom, finrank_intertwining_eq_sum_multiplicities]
  apply Finset.sum_congr rfl
  intro η _
  congr 1
  exact finrank_characterSpace_coind_hom φ η.representation χ

end FiniteGeneralLinear
