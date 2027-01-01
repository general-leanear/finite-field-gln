module

public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterSpaces
public import FiniteGeneralLinear.FiniteGroup.Induction.CoinductionReciprocity

/-! # Faithful models from a character line

If a character detects every nonzero subrepresentation and its eigenspace is
one-dimensional, the corresponding matrix-coefficient map into coinduction is
injective. If the coinduced representation is irreducible, this map is an
equivalence.

## References

- Moshe2008, Chapter 5, Whittaker models; Math738Lectures, Chapter 6, “Whittaker vectors” and
  “Whittaker model.”
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G H V : Type*} [Field k] [CharZero k] [Group G] [Group H] [Fintype H]
  [AddCommGroup V] [Module k V]
  (φ : H →* G) (ρ : Representation k G V) (χ : Character k H)

/-- Matrix coefficients formed by projecting onto a chosen character line. -/
def characterModelMap (e : characterSpace (ρ.comp φ) χ ≃ₗ[k] k) :
    ρ.IntertwiningMap (Representation.coind φ (characterRepresentation χ)) :=
  (coindHomEquiv φ ρ (characterRepresentation χ)).symm
    ((characterFunctionalEquiv (ρ.comp φ) χ).symm e.toLinearMap)

/-- The character-model map evaluates at the identity by the chosen coordinate on the character
line. -/
theorem characterModelMap_eigenvector (e : characterSpace (ρ.comp φ) χ ≃ₗ[k] k)
    (v : characterSpace (ρ.comp φ) χ) :
    (characterModelMap φ ρ χ e v.val).val 1 = e v := by
  change e (projectCharacterSpace (ρ.comp φ) χ (ρ 1 v.val)) = e v
  rw [ρ.map_one, Module.End.one_apply, projectCharacterSpace_of_mem]

/-- Detection of every subrepresentation makes the character model faithful. -/
theorem characterModelMap_injective (e : characterSpace (ρ.comp φ) χ ≃ₗ[k] k)
    (hdetect : ∀ S : Subrepresentation ρ, S ≠ ⊥ →
      characterSpace (S.toRepresentation.comp φ) χ ≠ ⊥) :
    Function.Injective (characterModelMap φ ρ χ e) := by
  let A := characterModelMap φ ρ χ e
  apply LinearMap.ker_eq_bot.mp
  by_contra hker
  have hS : A.ker ≠ ⊥ := by
    intro he
    exact hker (congrArg Subrepresentation.toSubmodule he)
  obtain ⟨v, hv, hn⟩ := (Submodule.ne_bot_iff _).mp (hdetect A.ker hS)
  have hv' : v.val ∈ characterSpace (ρ.comp φ) χ := by
    apply (mem_characterSpace _ _ _).mpr
    intro g
    exact congrArg Subtype.val ((mem_characterSpace _ _ _).mp hv g)
  have hz : e ⟨v.val, hv'⟩ = 0 := by
    have he := congrArg (fun f => f.val 1) (show A v.val = 0 from v.property)
    exact (characterModelMap_eigenvector φ ρ χ e ⟨v.val, hv'⟩).symm.trans he
  apply hn
  apply Subtype.ext
  exact congrArg (fun z : characterSpace (ρ.comp φ) χ => z.val)
    (e.injective (hz.trans (map_zero e).symm))

/-- An irreducible coinduced target identifies the detected representation completely. -/
def characterModelEquiv [Nontrivial V]
    [Representation.IsIrreducible (Representation.coind φ (characterRepresentation χ))]
    (e : characterSpace (ρ.comp φ) χ ≃ₗ[k] k)
    (hdetect : ∀ S : Subrepresentation ρ, S ≠ ⊥ →
      characterSpace (S.toRepresentation.comp φ) χ ≠ ⊥) :
    ρ.Equiv (Representation.coind φ (characterRepresentation χ)) := by
  let A := characterModelMap φ ρ χ e
  have hi := characterModelMap_injective φ ρ χ e hdetect
  have hn : A ≠ 0 := by
    intro he
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (hi (by change A v = A 0; rw [he]; rfl))
  exact A.ofBijective ⟨hi, (Representation.IsIrreducible.surjective_or_eq_zero A).resolve_right hn⟩

end FiniteGeneralLinear
