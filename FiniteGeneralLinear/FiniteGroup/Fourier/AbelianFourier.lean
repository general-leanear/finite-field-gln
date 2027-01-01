module

public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterSpaces
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Decomposition into character eigenspaces

The finite Fourier decomposition is valid for arbitrary complex representations
of a finite abelian group. It uses mathlib's finite Pontryagin duality.

## References

- Math738Lectures, Chapter 2, “Harmonic analysis for finite groups”;
Carmon2023, §2.1,
  character-space preliminaries.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]

/-- Projecting an eigenvector for a different character gives zero. -/
theorem characterProjection_orthogonal (ρ : Representation ℂ G V)
    {χ ω : Character ℂ G} (h : χ ≠ ω) {v : V} (hv : v ∈ characterSpace ρ ω) :
    characterProjection ρ χ v = 0 := by
  classical
  obtain ⟨g, hg⟩ : ∃ g, χ g ≠ ω g := by
    by_contra hn
    apply h
    apply DFunLike.ext
    intro g
    exact not_exists_not.mp hn g
  have he := characterProjection_action ρ χ g v
  rw [(mem_characterSpace ρ ω v).mp hv g, map_smul] at he
  have hz : ((ω g : ℂ) - (χ g : ℂ)) • characterProjection ρ χ v = 0 := by
    rw [sub_smul, he, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (fun e => hg (Units.ext e.symm)))

variable {A : Type*} [AddCommGroup A]

/-- The unit-valued character corresponding to an additive character. -/
def additiveCharacter (ψ : AddChar A ℂ) : Character ℂ (Multiplicative A) :=
  ψ.toMonoidHom.toHomUnits

@[simp] theorem additiveCharacter_apply (ψ : AddChar A ℂ) (a : A) :
    (additiveCharacter ψ (Multiplicative.ofAdd a) : ℂ) = ψ a := rfl

theorem additiveCharacter_injective :
    Function.Injective (additiveCharacter (A := A)) := by
  intro ψ χ h
  ext a
  exact congrArg (fun f : Character ℂ (Multiplicative A) =>
    (f (Multiplicative.ofAdd a) : ℂ)) h

variable [Fintype A]

/-- All the character projectors add to the identity. -/
theorem sum_characterProjection (ρ : Representation ℂ (Multiplicative A) V) (v : V) :
    ∑ ψ : AddChar A ℂ, characterProjection ρ (additiveCharacter ψ) v = v := by
  classical
  simp only [characterProjection_apply]
  rw [← Finset.smul_sum, Finset.sum_comm]
  have he (a : Multiplicative A) :
      ∑ ψ : AddChar A ℂ, (additiveCharacter ψ a : ℂ)⁻¹ • ρ a v =
        (if a = 1 then (Fintype.card A : ℂ) else 0) • ρ a v := by
    rw [← Finset.sum_smul]
    have hs : (∑ ψ : AddChar A ℂ, (additiveCharacter ψ a : ℂ)⁻¹) =
        if a = 1 then (Fintype.card A : ℂ) else 0 := by
      change (∑ ψ : AddChar A ℂ, (ψ a.toAdd)⁻¹) = _
      simp_rw [← AddChar.map_neg_eq_inv]
      simpa using AddChar.sum_apply_eq_ite (-a.toAdd)
    rw [hs]
  simp_rw [he]
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ρ.map_one, Module.End.one_apply, smul_smul]
  have hc : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Fintype.card_congr (Multiplicative.toAdd : Multiplicative A ≃ A)]
  rw [inv_mul_cancel₀ hc, one_smul]

/-- Fourier decomposition of a representation of a finite abelian group. -/
def characterDecompositionEquiv (ρ : Representation ℂ (Multiplicative A) V) :
    V ≃ₗ[ℂ] (∀ ψ : AddChar A ℂ, characterSpace ρ (additiveCharacter ψ)) where
  toFun v ψ := projectCharacterSpace ρ (additiveCharacter ψ) v
  invFun v := ∑ ψ, (v ψ).val
  left_inv v := sum_characterProjection ρ v
  right_inv v := by
    classical
    funext ψ
    apply Subtype.ext
    change characterProjection ρ (additiveCharacter ψ) (∑ χ, (v χ).val) = (v ψ).val
    rw [map_sum]
    rw [Finset.sum_eq_single ψ]
    · exact characterProjection_of_mem ρ _ (v ψ).property
    · intro χ _ hχ
      exact characterProjection_orthogonal ρ
        (fun h => hχ (additiveCharacter_injective h.symm)) (v χ).property
    · simp
  map_add' v w := by funext ψ; exact map_add _ v w
  map_smul' a v := by funext ψ; exact map_smul _ a v

omit [Fintype A] in
/-- Every nonzero representation has a nonzero character eigenspace. -/
theorem exists_nonzero_characterSpace (ρ : Representation ℂ (Multiplicative A) V)
    [Finite A] [Nontrivial V] :
    ∃ ψ : AddChar A ℂ, characterSpace ρ (additiveCharacter ψ) ≠ ⊥ := by
  classical
  let := Fintype.ofFinite A
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  by_contra h
  push Not at h
  apply hv
  rw [← sum_characterProjection ρ v]
  apply Finset.sum_eq_zero
  intro ψ _
  have hm := characterProjection_mem ρ (additiveCharacter ψ) v
  rwa [h ψ, Submodule.mem_bot] at hm

end FiniteGeneralLinear

namespace FiniteGeneralLinear

variable {A V : Type*} [CommGroup A] [AddCommGroup V] [Module ℂ V]

/-- Additive and unit-valued notation for the same complex characters. -/
def multiplicativeCharacterEquiv : AddChar (Additive A) ℂ ≃ Character ℂ A :=
  AddChar.toMonoidHomEquiv.trans MonoidHom.toHomUnitsMulEquiv.toEquiv

instance finite_complexCharacters [Finite A] : Finite (Character ℂ A) :=
  Finite.of_equiv (AddChar (Additive A) ℂ) multiplicativeCharacterEquiv

theorem sum_characterProjection_multiplicative [Fintype A] [Fintype (Character ℂ A)]
    (ρ : Representation ℂ A V) (v : V) :
    ∑ χ : Character ℂ A, characterProjection ρ χ v = v := by
  rw [← Equiv.sum_comp multiplicativeCharacterEquiv]
  have h := sum_characterProjection (A := Additive A) ρ v
  convert h using 1
  congr 2
  funext ψ
  unfold characterProjection averagingProjection
  congr 3
  · congr 1
    exact Fintype.card_congr
      ((Multiplicative.toAdd : Multiplicative (Additive A) ≃ Additive A).trans
        Additive.toMul).symm
  · exact Subsingleton.elim _ _

end FiniteGeneralLinear
