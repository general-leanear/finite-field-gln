module

public import FiniteGeneralLinear.FiniteGroup.Characters.IrreducibleCharacters

/-!
# One-dimensional representations

## References

- Related one-dimensional representation setup: Carmon2023, §2.1,
character-space preliminaries;
  §3.17, degree-one cuspidal representations.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G : Type*} [Field k] [Group G]

/-- A representation on the coefficient field is irreducible. -/
instance scalarRepresentation_irreducible (ρ : Representation k G k) :
    Representation.IsIrreducible ρ where
  exists_pair_ne := ⟨⊥, ⊤, fun h =>
    (bot_ne_top : (⊥ : Submodule k k) ≠ ⊤) (congrArg Subrepresentation.toSubmodule h)⟩
  eq_bot_or_eq_top S := by
    rcases eq_bot_or_eq_top S.toSubmodule with h | h
    · exact Or.inl (Subrepresentation.toSubmodule_injective h)
    · exact Or.inr (Subrepresentation.toSubmodule_injective h)

/-- The trivial irreducible character of a group. -/
def trivialIrreducibleCharacter : IrreducibleCharacter k G :=
  IrreducibleCharacter.ofRepresentation (Representation.trivial k G k)

@[simp]
theorem trivialIrreducibleCharacter_val (g : G) :
    (trivialIrreducibleCharacter (k := k) (G := G)).val g = 1 := by
  simp [trivialIrreducibleCharacter, IrreducibleCharacter.ofRepresentation,
    Representation.character, Representation.trivial]

theorem IrreducibleCharacter.apply_of_subsingleton {k G : Type*}
    [Field k] [IsAlgClosed k] [Group G] [Subsingleton G]
    (χ : IrreducibleCharacter k G) (g : G) : χ.val g = 1 := by
  let : IsMulCommutative G := IsMulCommutative.of_comm (fun _ _ => Subsingleton.elim _ _)
  rw [← IrreducibleCharacter.representation_character χ, Subsingleton.elim g 1,
    Representation.char_one,
    Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative χ.representation,
    Nat.cast_one]

theorem IrreducibleCharacter.eq_of_subsingleton {k G : Type*}
    [Field k] [IsAlgClosed k] [Group G] [Subsingleton G]
    (χ η : IrreducibleCharacter k G) : χ = η := by
  apply Subtype.ext
  funext g
  rw [χ.apply_of_subsingleton, η.apply_of_subsingleton]

end FiniteGeneralLinear
