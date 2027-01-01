module

public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterSpaces
public import FiniteGeneralLinear.FiniteGroup.Induction.CoinductionReciprocity
public import FiniteGeneralLinear.FiniteGroup.Constituents.IrreducibleEmbeddings
public import FiniteGeneralLinear.FiniteGroup.Constituents.SubrepresentationFunctors

/-! # Irreducible constituents detected by a character line

Character multiplicity is additive over the irreducible decomposition of a
finite-group representation. A character occurring once therefore detects
exactly one irreducible constituent, itself occurring once.

## References

- Related constituent decomposition: Carmon2023, §2.1, Theorem 2.5,
and Theorem 3.15 (parabolic
  Mackey multiplicity formula).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Representation k G V} {σ : Representation k G W}

theorem IsSubrepresentation.finrank_characterSpace_le [Module.Finite k W]
    (h : IsSubrepresentation ρ σ) (χ : Character k G) :
    Module.finrank k (characterSpace ρ χ) ≤ Module.finrank k (characterSpace σ χ) := by
  obtain ⟨A, hA⟩ := h
  exact LinearMap.finrank_le_finrank_of_injective (characterSpaceMap_injective A χ hA)

theorem IsSubrepresentation.characterSpace_eq_bot (h : IsSubrepresentation ρ σ)
    (χ : Character k G) (hσ : characterSpace σ χ = ⊥) : characterSpace ρ χ = ⊥ := by
  obtain ⟨A, hA⟩ := h
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hz : characterSpaceMap A χ ⟨v, hv⟩ = 0 := by
    apply Subtype.ext
    exact (Submodule.eq_bot_iff _).mp hσ _ (characterSpaceMap A χ ⟨v, hv⟩).property
  exact congrArg Subtype.val (characterSpaceMap_injective A χ hA (hz.trans (map_zero _).symm))

variable [Finite G] [CharZero k] [IsAlgClosed k] [Module.Finite k V]
  (ρ : Representation k G V) (H : Subgroup G) (χ : Character k H)

omit [IsAlgClosed k] [Module.Finite k V] in
theorem finrank_characterSpace_induced_hom :
    Module.finrank k (ρ.IntertwiningMap (induced H (characterRepresentation χ))) =
      Module.finrank k (characterSpace (ρ.comp H.subtype) χ) := by
  rw [(coindHomEquiv H.subtype ρ (characterRepresentation χ)).finrank_eq]
  exact finrank_characterFunctionals _ _

theorem finrank_characterSpace_eq_sum_multiplicities :
    Module.finrank k (characterSpace (ρ.comp H.subtype) χ) =
      ∑ η : IrreducibleCharacter k G,
        multiplicity η ρ * Module.finrank k (characterSpace
          (η.representation.comp H.subtype) χ) := by
  rw [← finrank_characterSpace_induced_hom ρ H χ,
    finrank_intertwining_eq_sum_multiplicities]
  apply Finset.sum_congr rfl
  intro η _
  congr 1
  exact finrank_characterSpace_induced_hom η.representation H χ

omit [Finite G] [CharZero k] [IsAlgClosed k] in
theorem characterSpace_ne_bot_iff_finrank_ne_zero :
    characterSpace (ρ.comp H.subtype) χ ≠ ⊥ ↔
      Module.finrank k (characterSpace (ρ.comp H.subtype) χ) ≠ 0 := by
  rw [← Submodule.nontrivial_iff_ne_bot, ← Module.finrank_pos_iff (R := k),
    Nat.pos_iff_ne_zero]

/-- A constituent detected by an ambient character line has multiplicity one,
and its own character eigenspace is a line.
-/
theorem multiplicity_one_of_characterSpace_line
    (hd : Module.finrank k (characterSpace (ρ.comp H.subtype) χ) = 1)
    (η : IrreducibleCharacter k G) (hη : IsSubrepresentation η.representation ρ)
    (hn : characterSpace (η.representation.comp H.subtype) χ ≠ ⊥) :
    multiplicity η ρ = 1 ∧
      Module.finrank k (characterSpace (η.representation.comp H.subtype) χ) = 1 := by
  classical
  let := irreducible_nontrivial η.representation
  have hm : multiplicity η ρ ≠ 0 := hη.finrank_ne_zero
  have hc := (characterSpace_ne_bot_iff_finrank_ne_zero η.representation H χ).mp hn
  have hle := Finset.single_le_sum
    (s := Finset.univ) (a := η)
    (f := fun η : IrreducibleCharacter k G => multiplicity η ρ *
      Module.finrank k (characterSpace (η.representation.comp H.subtype) χ))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ η)
  rw [← finrank_characterSpace_eq_sum_multiplicities, hd] at hle
  have hp : multiplicity η ρ *
      Module.finrank k (characterSpace (η.representation.comp H.subtype) χ) = 1 := by
    exact Nat.le_antisymm hle (Nat.pos_of_ne_zero (mul_ne_zero hm hc))
  exact mul_eq_one.mp hp

theorem existsUnique_characterSpace_constituent
    (hd : Module.finrank k (characterSpace (ρ.comp H.subtype) χ) = 1) :
    ∃! η : IrreducibleCharacter k G,
      IsSubrepresentation η.representation ρ ∧
        characterSpace (η.representation.comp H.subtype) χ ≠ ⊥ := by
  classical
  let t (η : IrreducibleCharacter k G) := multiplicity η ρ *
    Module.finrank k (characterSpace (η.representation.comp H.subtype) χ)
  have hs : ∑ η, t η = 1 :=
    (finrank_characterSpace_eq_sum_multiplicities ρ H χ).symm.trans hd
  have he : ∃ η, t η ≠ 0 := by
    by_contra! h
    have hz : ∑ η, t η = 0 := Finset.sum_eq_zero (fun η _ => h η)
    omega
  obtain ⟨η, hη⟩ := he
  refine ⟨η, ⟨isSubrepresentation_of_finrank_ne_zero (mul_ne_zero_iff.mp hη).1,
    (characterSpace_ne_bot_iff_finrank_ne_zero η.representation H χ).mpr
      (mul_ne_zero_iff.mp hη).2⟩, ?_⟩
  intro ζ hζ
  by_contra hne
  let := irreducible_nontrivial ζ.representation
  have hζm : multiplicity ζ ρ ≠ 0 := hζ.1.finrank_ne_zero
  have hζc := (characterSpace_ne_bot_iff_finrank_ne_zero ζ.representation H χ).mp hζ.2
  have hζt : t ζ ≠ 0 := mul_ne_zero hζm hζc
  have he := Finset.sum_erase_add (Finset.univ : Finset (IrreducibleCharacter k G))
    t (Finset.mem_univ η)
  have hle : t ζ ≤ ∑ a ∈ Finset.univ.erase η, t a :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp [hne])
  rw [hs] at he
  omega

end FiniteGeneralLinear
