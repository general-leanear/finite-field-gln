module

public import FiniteGeneralLinear.FiniteGroup.Bessel.CharacterBessel
public import FiniteGeneralLinear.FiniteGroup.Induction.CoinductionReciprocity

/-! # Unique models from a character occurring with multiplicity one

## References

- Related character-line model: Carmon2023, §2.1, Definition 2.1
(character-isotypic Jacquet
  space) and Theorem 2.5 (Frobenius reciprocity); Moshe2008, Chapter 5, Whittaker models.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V]
  (ρ : Representation k G V) (H : Subgroup G) (χ : Character k H)

/-- Linear functionals transforming by `χ` under the restriction of `ρ` to `H`. -/
abbrev CharacterFunctionals :=
  Representation.IntertwiningMap (ρ.comp H.subtype) (characterRepresentation χ)

/-- Send a vector to its matrix coefficient against a character functional, using Frobenius
reciprocity. -/
def characterFunctionalModelMap (ℓ : CharacterFunctionals ρ H χ) :
    ρ.IntertwiningMap (induced H (characterRepresentation χ)) :=
  (coindHomEquiv H.subtype ρ (characterRepresentation χ)).symm ℓ

@[simp] theorem characterFunctionalModelMap_apply (ℓ : CharacterFunctionals ρ H χ)
    (v : V) (g : G) : (characterFunctionalModelMap ρ H χ ℓ v).val g = ℓ (ρ g v) := rfl

theorem characterFunctionalModelMap_ne_zero {ℓ : CharacterFunctionals ρ H χ} (hℓ : ℓ ≠ 0) :
    characterFunctionalModelMap ρ H χ ℓ ≠ 0 :=
  ((coindHomEquiv H.subtype ρ (characterRepresentation χ)).symm.map_ne_zero_iff).mpr hℓ

theorem characterFunctionalModelMap_injective [Representation.IsIrreducible ρ]
    {ℓ : CharacterFunctionals ρ H χ} (hℓ : ℓ ≠ 0) :
    Function.Injective (characterFunctionalModelMap ρ H χ ℓ) :=
  (Representation.IsIrreducible.injective_or_eq_zero _).resolve_right
    (characterFunctionalModelMap_ne_zero ρ H χ hℓ)

/-- The image of a representation in the induced character model determined by the chosen
functional. -/
def characterFunctionalModel (ℓ : CharacterFunctionals ρ H χ) :
    Subrepresentation (induced H (characterRepresentation χ)) :=
  (characterFunctionalModelMap ρ H χ ℓ).range

/-- Realize an irreducible representation as its induced-function model using a nonzero character
functional. -/
def characterFunctionalModelEquiv [Representation.IsIrreducible ρ]
    (ℓ : CharacterFunctionals ρ H χ) (hℓ : ℓ ≠ 0) :
    ρ.Equiv (characterFunctionalModel ρ H χ ℓ).toRepresentation :=
  intertwinerRangeEquiv _ (characterFunctionalModelMap_injective ρ H χ hℓ)

variable [CharZero k] [Module.Finite k V] [Finite H]

omit [Module.Finite k V] in
/-- Multiplicity one makes the image model independent of the functional. -/
theorem characterFunctionalModel_eq
    (hd : Module.finrank k (characterSpace (ρ.comp H.subtype) χ) = 1)
    (ℓ m : CharacterFunctionals ρ H χ) (hℓ : ℓ ≠ 0) (hm : m ≠ 0) :
    characterFunctionalModel ρ H χ ℓ = characterFunctionalModel ρ H χ m := by
  have hf : Module.finrank k (CharacterFunctionals ρ H χ) = 1 :=
    (finrank_characterFunctionals _ _).trans hd
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' ℓ hℓ).mp hf m
  have ha0 : a ≠ 0 := by intro hz; apply hm; rw [← ha, hz, zero_smul]
  have he : characterFunctionalModelMap ρ H χ m = a • characterFunctionalModelMap ρ H χ ℓ := by
    rw [← ha]
    exact map_smul _ _ _
  apply Subrepresentation.toSubmodule_injective
  change LinearMap.range (characterFunctionalModelMap ρ H χ ℓ).toLinearMap =
    LinearMap.range (characterFunctionalModelMap ρ H χ m).toLinearMap
  rw [he]
  exact (LinearMap.range_smul _ a ha0).symm

theorem besselCoefficient_mem_characterFunctionalModel [Fintype H]
    (hd : Module.finrank k (characterSpace (ρ.comp H.subtype) χ) = 1)
    (ℓ : CharacterFunctionals ρ H χ) (hℓ : ℓ ≠ 0) :
    ∃ W : (characterFunctionalModel ρ H χ ℓ).toSubmodule,
      W.val.val = besselCoefficient ρ H χ := by
  obtain ⟨v, hv⟩ := exists_normalized_characterVector ρ H χ ℓ hℓ
  refine ⟨⟨characterFunctionalModelMap ρ H χ ℓ v.val, ⟨v.val, rfl⟩⟩, ?_⟩
  funext g
  exact (besselCoefficient_eq_functional ρ H χ ℓ v hv hd g).symm

omit [Module.Finite k V] in
/-- The model is the unique subrepresentation of the induced representation
isomorphic to the given irreducible.
-/
theorem characterFunctionalModel_unique [Representation.IsIrreducible ρ]
    (hd : Module.finrank k (characterSpace (ρ.comp H.subtype) χ) = 1)
    (ℓ : CharacterFunctionals ρ H χ) (hℓ : ℓ ≠ 0)
    (S : Subrepresentation (induced H (characterRepresentation χ)))
    (hS : Nonempty (ρ.Equiv S.toRepresentation)) : S = characterFunctionalModel ρ H χ ℓ := by
  obtain ⟨e⟩ := hS
  let A := (subrepresentationInclusion S).comp e.toIntertwiningMap
  have hA : Function.Injective A := Subtype.val_injective.comp e.injective
  let m := coindHomEquiv H.subtype ρ (characterRepresentation χ) A
  have hm : m ≠ 0 := by
    apply (coindHomEquiv H.subtype ρ (characterRepresentation χ)).map_ne_zero_iff.mpr
    let := irreducible_nontrivial ρ
    intro hz
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (hA (by rw [hz]; rfl))
  have heA : characterFunctionalModelMap ρ H χ m = A :=
    (coindHomEquiv H.subtype ρ (characterRepresentation χ)).symm_apply_apply A
  have hr : A.range = S := by
    apply Subrepresentation.toSubmodule_injective
    ext f
    constructor
    · rintro ⟨v, rfl⟩
      exact (e v).property
    · intro hf
      refine ⟨e.symm ⟨f, hf⟩, ?_⟩
      change (e (e.symm ⟨f, hf⟩)).val = f
      rw [e.apply_symm_apply]
  calc
    S = characterFunctionalModel ρ H χ m := by unfold characterFunctionalModel; rw [heA, hr]
    _ = characterFunctionalModel ρ H χ ℓ :=
      (characterFunctionalModel_eq ρ H χ hd ℓ m hℓ hm).symm

theorem existsUnique_characterFunctionalModel [Representation.IsIrreducible ρ]
    (hd : Module.finrank k (characterSpace (ρ.comp H.subtype) χ) = 1) :
    ∃! S : Subrepresentation (induced H (characterRepresentation χ)),
      Nonempty (ρ.Equiv S.toRepresentation) := by
  have hf : Module.finrank k (CharacterFunctionals ρ H χ) = 1 :=
    (finrank_characterFunctionals _ _).trans hd
  obtain ⟨ℓ, hℓ⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k)).mp
    (hf.symm ▸ Nat.zero_lt_one)
  exact ⟨characterFunctionalModel ρ H χ ℓ,
    ⟨characterFunctionalModelEquiv ρ H χ ℓ hℓ⟩,
    fun S hS => characterFunctionalModel_unique ρ H χ hd ℓ hℓ S hS⟩

omit [Finite H] in
/-- Within the irreducible model, right covariance and the value at the
identity characterize the normalized Bessel coefficient.
-/
theorem besselCoefficient_model_unique [Fintype H] [Representation.IsIrreducible ρ]
    (hd : Module.finrank k (characterSpace (ρ.comp H.subtype) χ) = 1)
    (ℓ : CharacterFunctionals ρ H χ) (hℓ : ℓ ≠ 0)
    (W : InducedSpace H (characterRepresentation χ))
    (hW : W ∈ (characterFunctionalModel ρ H χ ℓ).toSubmodule)
    (hu : W ∈ characterSpace ((induced H (characterRepresentation χ)).comp H.subtype) χ)
    (hone : W.val 1 = 1) : W.val = besselCoefficient ρ H χ := by
  obtain ⟨v, hv⟩ := hW
  change characterFunctionalModelMap ρ H χ ℓ v = W at hv
  have heig : v ∈ characterSpace (ρ.comp H.subtype) χ := by
    apply (mem_characterSpace _ _ _).mpr
    intro u
    apply characterFunctionalModelMap_injective ρ H χ hℓ
    change characterFunctionalModelMap ρ H χ ℓ (ρ u.val v) =
      characterFunctionalModelMap ρ H χ ℓ ((χ u : k) • v)
    rw [(characterFunctionalModelMap ρ H χ ℓ).isIntertwining, map_smul, hv]
    exact (mem_characterSpace _ _ _).mp hu u
  have hnorm : ℓ v = 1 := by
    have h := congrArg (fun f => f.val 1) hv
    simpa only [characterFunctionalModelMap_apply, map_one, Module.End.one_apply, hone] using h
  funext g
  exact (congrArg (fun f => f.val g) hv).symm.trans
    (besselCoefficient_eq_functional ρ H χ ℓ ⟨v, heig⟩ hnorm hd g).symm

end FiniteGeneralLinear
