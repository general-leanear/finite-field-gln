module

public import FiniteGeneralLinear.FiniteGroup.Characters.IrreducibleCharacters
public import FiniteGeneralLinear.FiniteGroup.Constituents.SubrepresentationFunctors

/-! # Minimal-dimensional irreducible constituents

## References

- Related irreducible constituent selection: Carmon2023, §2.1,
Theorem 2.5; Theorem 3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [Finite G]
  [AddCommGroup V] [Module k V] [Module.Finite k V] [Nontrivial V]
  (ρ : Representation k G V)

theorem exists_irreducible_character_constituent :
    ∃ χ : IrreducibleCharacter k G, IsSubrepresentation χ.representation ρ := by
  obtain ⟨S, hS⟩ := exists_irreducible_subrepresentation ρ
  let := hS
  let χ := IrreducibleCharacter.ofRepresentation S.toRepresentation
  obtain ⟨e⟩ := (irreducible_equiv_iff_character_eq χ.representation S.toRepresentation).mpr
    (IrreducibleCharacter.representation_character χ)
  exact ⟨χ, (IsSubrepresentation.of_equiv e).trans
    ⟨subrepresentationInclusion S, Subtype.val_injective⟩⟩

theorem exists_constituent_dimension : ∃ d : ℕ, ∃ χ : IrreducibleCharacter k G,
    IsSubrepresentation χ.representation ρ ∧ χ.dimension = d := by
  obtain ⟨χ, hχ⟩ := exists_irreducible_character_constituent ρ
  exact ⟨χ.dimension, χ, hχ, rfl⟩

open Classical in
/-- A chosen irreducible constituent having the least possible dimension.
Uniqueness requires additional information about the representation. -/
def minimalConstituent : IrreducibleCharacter k G :=
  (Nat.find_spec (exists_constituent_dimension ρ)).choose

theorem minimalConstituent_embedding :
    IsSubrepresentation (minimalConstituent ρ).representation ρ := by
  classical
  exact (Nat.find_spec (exists_constituent_dimension ρ)).choose_spec.1

theorem minimalConstituent_dimension_le (χ : IrreducibleCharacter k G)
    (hχ : IsSubrepresentation χ.representation ρ) :
    (minimalConstituent ρ).dimension ≤ χ.dimension := by
  classical
  change (Nat.find_spec (exists_constituent_dimension ρ)).choose.dimension ≤ χ.dimension
  rw [(Nat.find_spec (exists_constituent_dimension ρ)).choose_spec.2]
  exact Nat.find_min' (exists_constituent_dimension ρ) ⟨χ, hχ, rfl⟩

end FiniteGeneralLinear
