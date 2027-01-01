module

public import FiniteGeneralLinear.FiniteGroup.Representations.OneDimensional
public import FiniteGeneralLinear.Whittaker.Characters.BorelGeneration
public import FiniteGeneralLinear.ParabolicInduction.Support.RankOneCharacters
public import FiniteGeneralLinear.ParabolicInduction.Support.SupportPartitions
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # One-dimensional constituents of a scalar principal series

Frobenius reciprocity identifies the Borel action of a one-dimensional
constituent. The normal closure of the Borel then identifies its action
on the whole general linear group.

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F V : Type*} [Field F] [Finite F] {n : ℕ}
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

omit [Finite F] in
/-- A one-dimensional representation with a nonzero Borel functional is the corresponding
determinant character. -/
theorem equiv_character_of_borelFunctional
    (ρ : Representation ℂ (GeneralLinear n F) V)
    (α : Fˣ →* ℂˣ) (hd : Module.finrank ℂ V = 1)
    (ℓ : CharacterFunctionals ρ (borel n)
      ((determinantCharacter α n).comp (borel n).subtype)) (hℓ : ℓ ≠ 0) :
    Nonempty (ρ.Equiv (characterRepresentation (determinantCharacter α n))) := by
  let ρ' := determinantTwist ρ α⁻¹
  have hh : ρ'.asGroupHom = 1 := by
    apply Whittaker.generalLinearHom_eq_one_of_borel
    intro g hg
    apply Units.ext
    change ρ' g = 1
    have he := action_eq_scalar_of_characterFunctional ρ (borel n)
      ((determinantCharacter α n).comp (borel n).subtype) hd ℓ hℓ ⟨g, hg⟩
    ext v
    simp only [ρ', determinantTwist, characterTwist_apply, determinantCharacter,
      MonoidHom.comp_apply, MonoidHom.inv_apply, Units.val_inv_eq_inv_val,
      Module.End.one_apply]
    change ρ g = (α (Matrix.GeneralLinearGroup.det g) : ℂ) • 1 at he
    rw [he, LinearMap.smul_apply, Module.End.one_apply, smul_smul,
      inv_mul_cancel₀ (Units.ne_zero _), one_smul]
  have hρ (g : GeneralLinear n F) (v : V) :
      ρ g v = (α (Matrix.GeneralLinearGroup.det g) : ℂ) • v := by
    have he := congrArg (fun f : GeneralLinear n F →* Units (Module.End ℂ V) =>
      (f g).val v) hh
    simp only [Representation.asGroupHom_apply, MonoidHom.one_apply, Units.val_one,
      Module.End.one_apply, ρ', determinantTwist, characterTwist_apply,
      determinantCharacter, MonoidHom.comp_apply, MonoidHom.inv_apply,
      Units.val_inv_eq_inv_val] at he
    have he' := congrArg (fun w => (α (Matrix.GeneralLinearGroup.det g) : ℂ) • w) he
    simpa only [smul_smul, mul_inv_cancel₀ (Units.ne_zero _), one_smul] using he'
  let e : V ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq V ℂ (by simpa using hd)
  exact ⟨Representation.Equiv.mk e (by
    intro g
    ext v
    change e (ρ g v) = (α (Matrix.GeneralLinearGroup.det g) : ℂ) * e v
    rw [hρ, map_smul, smul_eq_mul])⟩

/-- The rank-one inducing character determines a one-dimensional
constituent with homogeneous cuspidal support, over every finite field.
-/
theorem equiv_determinant_of_finrank_one_support
    (ρ : Representation ℂ (GeneralLinear n F) V) [Representation.IsIrreducible ρ]
    (α : Fˣ →* ℂˣ) (hd : Module.finrank ℂ V = 1)
    (hs : cuspidalSupport ρ = n • ({rankOneCharacterClass α} :
      Multiset (GeneralLinearIrreducible F ℂ))) :
    Nonempty (ρ.Equiv (characterRepresentation (determinantCharacter α n))) := by
  classical
  let B := BlockDecomposition.ofComposition (Composition.ones n)
  let S : Fin B.length → Multiset (GeneralLinearIrreducible F ℂ) :=
    fun _ => {rankOneCharacterClass α}
  have hsize (i : Fin B.length) : B.size i = 1 := by
    change (List.replicate n 1).get i = 1
    exact List.getElem_replicate i.isLt
  have hsum : ∑ i, S i = cuspidalSupport ρ := by
    rw [hs]
    change (∑ _ : Fin B.length, ({rankOneCharacterClass α} :
      Multiset (GeneralLinearIrreducible F ℂ))) = n • {rankOneCharacterClass α}
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hlen : B.length = n := by
      change (List.replicate n 1).length = n
      exact List.length_replicate
    rw [hlen]
  have hdeg (i : Fin B.length) : ((S i).map Sigma.fst).sum = B.size i := by
    rw [hsize]
    simp [S]
  obtain ⟨τ, he, ht⟩ := exists_inducing_factors_of_support_partition ρ B S hsum hdeg
  have hτ (i : Fin B.length) (g : GeneralLinear (B.size i) F) :
      (τ i).val g = (α (Matrix.GeneralLinearGroup.det g) : ℂ) := by
    have hc := class_eq_of_cuspidalSupport_singleton (τ i).representation
      (rankOneCharacterClass α) (ht i)
    rw [generalLinearIrreducibleClass_representation] at hc
    have h :
        ∀ (d : ℕ) (χ : IrreducibleCharacter ℂ (GeneralLinear d F)),
          (⟨d, χ⟩ : GeneralLinearIrreducible F ℂ) = rankOneCharacterClass α →
          ∀ g, χ.val g = (α (Matrix.GeneralLinearGroup.det g) : ℂ) := by
      intro d χ h g
      have heq : d = 1 := congrArg Sigma.fst h
      subst d
      have hχ : χ = (rankOneCharacterClass α).2 := eq_of_heq (Sigma.mk.inj h).2
      rw [hχ, rankOneCharacterClass_character]
    exact h _ _ hc g
  let δ := (determinantCharacter α n).comp B.parabolic.subtype
  have hchar : Representation.character
      ((externalTensorFamily (fun i => (τ i).representation)).comp B.projection) =
        (characterRepresentation δ).character := by
    funext p
    change (externalTensorFamily (fun i => (τ i).representation)).character
      (B.projection p) = _
    rw [externalTensorFamily_character, characterRepresentation_character]
    simp only [IrreducibleCharacter.representation_character, hτ]
    change (∏ i, (α (Matrix.GeneralLinearGroup.det (B.projection p i)) : ℂ)) =
      (α (Matrix.GeneralLinearGroup.det p.val) : ℂ)
    rw [B.determinant_projection, map_prod, Units.coe_prod]
  obtain ⟨e⟩ := (representation_equiv_iff_character_eq _ _).mpr hchar
  have he' := he.trans (IsSubrepresentation.of_equiv (coindEquiv B.parabolic.subtype e))
  obtain ⟨A, hA⟩ := he'
  have hnA : A ≠ 0 := by
    let := irreducible_nontrivial ρ
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    intro hz
    exact hv (hA (by rw [hz]; rfl))
  let ℓ := coindHomEquiv B.parabolic.subtype ρ (characterRepresentation δ) A
  have hnℓ : ℓ ≠ 0 := (coindHomEquiv B.parabolic.subtype ρ
    (characterRepresentation δ)).map_ne_zero_iff.mpr hnA
  exact equiv_character_of_borelFunctional ρ α hd ℓ hnℓ

end FiniteGeneralLinear
