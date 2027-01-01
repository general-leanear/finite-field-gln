module

public import FiniteGeneralLinear.Whittaker.Characters.Unipotent
public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterSpaces
public import FiniteGeneralLinear.FiniteGroup.Induction.InducedEvaluation

/-!
# Whittaker vectors, functionals, and realizations

All definitions include degree zero. The nontriviality assumption on the
additive character is only needed for the uniqueness and support theorems.

## References

- Carmon2023, §§4.1–4.2, Definitions 4.11 and 4.14
(Zelevinsky and Whittaker vectors);
  Roditty2010, §2.4, pp. 9–12; SoudryZelingher2023, §2B1; Math738Lectures, Chapter 6, “Whittaker
  models.”
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F V : Type*} [Field F] {n : ℕ} [AddCommGroup V] [Module ℂ V]

/-- The space of standard Whittaker vectors. -/
abbrev vectors (π : Representation ℂ (GeneralLinear n F) V) (ψ : AddChar F ℂ) :=
  characterSpace (π.comp (upperUnipotent n).subtype) (character ψ)

theorem mem_vectors (π : Representation ℂ (GeneralLinear n F) V) (ψ : AddChar F ℂ) (v : V) :
    v ∈ vectors π ψ ↔ ∀ u : upperUnipotent n,
      π u.val v = ψ (simpleRootSum u.val.val) • v := by
  simp only [vectors, mem_characterSpace, MonoidHom.comp_apply, Subgroup.subtype_apply,
    character_val]

theorem vectors_eq_jacquet (π : Representation ℂ (GeneralLinear n F) V) (ψ : AddChar F ℂ) :
    vectors π ψ = jacquet π (upperUnipotent n) (character ψ) :=
  (jacquet_eq_characterSpace _ _ _).symm

/-- Genericity means that the Whittaker eigenspace is nonzero. -/
def IsGeneric (π : Representation ℂ (GeneralLinear n F) V) (ψ : AddChar F ℂ) : Prop :=
  vectors π ψ ≠ ⊥

/-- Whittaker type means that the Whittaker eigenspace has dimension one. -/
def IsWhittakerType (π : Representation ℂ (GeneralLinear n F) V) (ψ : AddChar F ℂ) : Prop :=
  Module.finrank ℂ (vectors π ψ) = 1

/-- The representation induced from the standard nondegenerate character. -/
abbrev gelfandGraev (ψ : AddChar F ℂ) :=
  induced (upperUnipotent n) (characterRepresentation (character ψ))

/-- The space of Whittaker functionals, including the zero functional. -/
abbrev functionals (π : Representation ℂ (GeneralLinear n F) V) (ψ : AddChar F ℂ) :=
  Representation.IntertwiningMap (π.comp (upperUnipotent n).subtype)
    (characterRepresentation (character ψ))

theorem isGeneric_iff_exists (π : Representation ℂ (GeneralLinear n F) V) (ψ : AddChar F ℂ) :
    IsGeneric π ψ ↔ ∃ v : V, v ≠ 0 ∧ ∀ u : upperUnipotent n,
      π u.val v = ψ (simpleRootSum u.val.val) • v := by
  rw [IsGeneric, Submodule.ne_bot_iff]
  simp only [mem_vectors]
  exact ⟨fun ⟨v, hv, hn⟩ => ⟨v, hn, hv⟩, fun ⟨v, hn, hv⟩ => ⟨v, hv, hn⟩⟩

theorem isWhittakerType_generic (π : Representation ℂ (GeneralLinear n F) V)
    (ψ : AddChar F ℂ) (hπ : IsWhittakerType π ψ) : IsGeneric π ψ := by
  intro he
  have h := hπ
  change Module.finrank ℂ (vectors π ψ) = 1 at h
  rw [he, finrank_bot] at h
  omega

/-- The usual matrix coefficient `g ↦ ℓ(π(g)v)`, as an intertwiner. -/
def modelMap (π : Representation ℂ (GeneralLinear n F) V) (ψ : AddChar F ℂ)
    (ℓ : functionals π ψ) : π.IntertwiningMap (gelfandGraev (n := n) ψ) :=
  (coindHomEquiv (upperUnipotent n).subtype π (characterRepresentation (character ψ))).symm ℓ

@[simp]
theorem modelMap_apply (π : Representation ℂ (GeneralLinear n F) V) (ψ : AddChar F ℂ)
    (ℓ : functionals π ψ) (v : V) (g : GeneralLinear n F) :
    (modelMap π ψ ℓ v).val g = ℓ (π g v) := rfl

theorem modelMap_ne_zero (π : Representation ℂ (GeneralLinear n F) V) (ψ : AddChar F ℂ)
    {ℓ : functionals π ψ} (hℓ : ℓ ≠ 0) : modelMap π ψ ℓ ≠ 0 := by
  exact ((coindHomEquiv (upperUnipotent n).subtype π
    (characterRepresentation (character ψ))).symm.map_ne_zero_iff).mpr hℓ

/-- A nonzero Whittaker functional realizes an irreducible representation faithfully. -/
theorem modelMap_injective (π : Representation ℂ (GeneralLinear n F) V)
    [Representation.IsIrreducible π] (ψ : AddChar F ℂ)
    {ℓ : functionals π ψ} (hℓ : ℓ ≠ 0) : Function.Injective (modelMap π ψ ℓ) :=
  (Representation.IsIrreducible.injective_or_eq_zero _).resolve_right (modelMap_ne_zero π ψ hℓ)

/-- The image realization attached to a Whittaker functional. -/
def model (π : Representation ℂ (GeneralLinear n F) V) (ψ : AddChar F ℂ)
    (ℓ : functionals π ψ) : Subrepresentation (gelfandGraev (n := n) ψ) :=
  (modelMap π ψ ℓ).range

/-- Realize an irreducible representation in its Whittaker model using a nonzero Whittaker
functional. -/
def modelEquiv (π : Representation ℂ (GeneralLinear n F) V)
    [Representation.IsIrreducible π] (ψ : AddChar F ℂ)
    (ℓ : functionals π ψ) (hℓ : ℓ ≠ 0) : π.Equiv (model π ψ ℓ).toRepresentation :=
  intertwinerRangeEquiv _ (modelMap_injective π ψ hℓ)

section Finite

variable [Finite F] [Module.Finite ℂ V]

omit [Module.Finite ℂ V] in
theorem finrank_functionals (π : Representation ℂ (GeneralLinear n F) V) (ψ : AddChar F ℂ) :
    Module.finrank ℂ (functionals π ψ) = Module.finrank ℂ (vectors π ψ) :=
  finrank_characterFunctionals _ _

theorem isGeneric_iff_functional (π : Representation ℂ (GeneralLinear n F) V)
    (ψ : AddChar F ℂ) : IsGeneric π ψ ↔ ∃ ℓ : functionals π ψ, ℓ ≠ 0 := by
  rw [← Module.finrank_pos_iff_exists_ne_zero (R := ℂ), finrank_functionals]
  rw [Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot]
  rfl

omit [Module.Finite ℂ V] in
theorem finrank_gelfandGraev_hom (π : Representation ℂ (GeneralLinear n F) V)
    (ψ : AddChar F ℂ) : Module.finrank ℂ (π.IntertwiningMap (gelfandGraev (n := n) ψ)) =
      Module.finrank ℂ (vectors π ψ) := by
  rw [(coindHomEquiv (upperUnipotent n).subtype π
    (characterRepresentation (character ψ))).finrank_eq]
  exact finrank_functionals π ψ

theorem isGeneric_iff_occurs (π : Representation ℂ (GeneralLinear n F) V)
    [Representation.IsIrreducible π] (ψ : AddChar F ℂ) :
    IsGeneric π ψ ↔ IsSubrepresentation π (gelfandGraev (n := n) ψ) := by
  rw [isGeneric_iff_functional]
  constructor
  · rintro ⟨ℓ, hℓ⟩
    exact ⟨modelMap π ψ ℓ, modelMap_injective π ψ hℓ⟩
  · rintro ⟨A, hA⟩
    let e := coindHomEquiv (upperUnipotent n).subtype π (characterRepresentation (character ψ))
    refine ⟨e A, e.map_ne_zero_iff.mpr ?_⟩
    let := irreducible_nontrivial π
    intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (hA (by rw [h]; rfl))

end Finite

end FiniteGeneralLinear.Whittaker
