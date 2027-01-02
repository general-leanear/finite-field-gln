module

public import FiniteGeneralLinear.Whittaker.Models.Bruhat
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Gelfand--Graev multiplicity one and uniqueness of Whittaker models

## References

- Carmon2023, §4.2, Proposition 4.18 (Whittaker multiplicity at most
one); Math738Lectures,
  Theorem 6.2; Moshe2008, Chapter 5, §5.1.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F V : Type*} [Field F] [Finite F] {n : ℕ}
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

/-- The Gelfand--Graev endomorphism algebra is commutative. -/
theorem gelfandGraev_end_commutative (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) :
    ∀ A B : (gelfandGraev (n := n) ψ).IntertwiningMap (gelfandGraev ψ), A * B = B * A := by
  exact induced_end_commutative_of_anti (character ψ) reflectionEquiv reflection_mul
    (biCharacter_reflection ψ hψ)

/-- Gelfand--Graev: induction of a nondegenerate character is multiplicity free. -/
theorem gelfandGraev_multiplicityFree (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) :
    IsMultiplicityFree (gelfandGraev (n := n) ψ) :=
  multiplicityFree_of_end_commutative _ (gelfandGraev_end_commutative ψ hψ)

/-- Every irreducible representation has at most one Whittaker vector up to scale. -/
theorem finrank_vectors_le_one (π : Representation ℂ (GeneralLinear n F) V)
    [Representation.IsIrreducible π] (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) :
    Module.finrank ℂ (vectors π ψ) ≤ 1 := by
  rw [← finrank_gelfandGraev_hom]
  exact finrank_hom_le_one_of_end_commutative _ (gelfandGraev_end_commutative ψ hψ) π

/-- Irreducible generic representations are of Whittaker type. -/
theorem irreducible_generic_whittakerType (π : Representation ℂ (GeneralLinear n F) V)
    [Representation.IsIrreducible π] (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (hπ : IsGeneric π ψ) : IsWhittakerType π ψ := by
  apply Nat.le_antisymm (finrank_vectors_le_one π ψ hψ)
  have : Nontrivial (vectors π ψ) := (Submodule.nontrivial_iff_ne_bot).mpr hπ
  exact Module.finrank_pos

/-- The image in the Gelfand--Graev representation is independent of the
choice of a nonzero Whittaker functional.
-/
theorem model_eq (π : Representation ℂ (GeneralLinear n F) V)
    [Representation.IsIrreducible π] (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (ℓ m : functionals π ψ) (hℓ : ℓ ≠ 0) (hm : m ≠ 0) : model π ψ ℓ = model π ψ m := by
  have hg : IsGeneric π ψ := (isGeneric_iff_functional π ψ).mpr ⟨ℓ, hℓ⟩
  have hd : Module.finrank ℂ (functionals π ψ) = 1 := by
    rw [finrank_functionals]
    exact irreducible_generic_whittakerType π ψ hψ hg
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' ℓ hℓ).mp hd m
  have hc0 : c ≠ 0 := by intro hz; apply hm; rw [← hc, hz, zero_smul]
  have he : modelMap π ψ m = c • modelMap π ψ ℓ := by
    rw [← hc]
    exact map_smul _ _ _
  apply Subrepresentation.toSubmodule_injective
  change LinearMap.range (modelMap π ψ ℓ).toLinearMap =
    LinearMap.range (modelMap π ψ m).toLinearMap
  rw [he]
  change LinearMap.range (modelMap π ψ ℓ).toLinearMap =
    LinearMap.range (c • (modelMap π ψ ℓ).toLinearMap)
  exact (LinearMap.range_smul _ c hc0).symm

/-- The unique image realization of an irreducible generic representation. -/
def canonicalModel (π : Representation ℂ (GeneralLinear n F) V) (ψ : AddChar F ℂ)
    (hπ : IsGeneric π ψ) : Subrepresentation (gelfandGraev (n := n) ψ) :=
  model π ψ (Classical.choose ((isGeneric_iff_functional π ψ).mp hπ))

/-- Identify a generic irreducible representation with its canonical Whittaker model. -/
def canonicalModelEquiv (π : Representation ℂ (GeneralLinear n F) V)
    [Representation.IsIrreducible π] (ψ : AddChar F ℂ) (hπ : IsGeneric π ψ) :
    π.Equiv (canonicalModel π ψ hπ).toRepresentation :=
  modelEquiv π ψ _ (Classical.choose_spec ((isGeneric_iff_functional π ψ).mp hπ))

/-- Every embedding in the Gelfand--Graev representation has the canonical image. -/
theorem embedding_range_eq_canonicalModel (π : Representation ℂ (GeneralLinear n F) V)
    [Representation.IsIrreducible π] (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (hπ : IsGeneric π ψ) (A : π.IntertwiningMap (gelfandGraev ψ)) (hA : Function.Injective A) :
    A.range = canonicalModel π ψ hπ := by
  let e := coindHomEquiv (upperUnipotent n).subtype π (characterRepresentation (character ψ))
  have hA0 : A ≠ 0 := by
    let := irreducible_nontrivial π
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    intro h
    exact hv (hA (by rw [h]; rfl))
  have he : modelMap π ψ (e A) = A := e.symm_apply_apply A
  rw [← he]
  exact model_eq π ψ hψ (e A) _ (e.map_ne_zero_iff.mpr hA0)
    (Classical.choose_spec ((isGeneric_iff_functional π ψ).mp hπ))

/-- The Whittaker model is the unique invariant subspace isomorphic to `π`. -/
theorem canonicalModel_unique (π : Representation ℂ (GeneralLinear n F) V)
    [Representation.IsIrreducible π] (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (hπ : IsGeneric π ψ) (S : Subrepresentation (gelfandGraev (n := n) ψ))
    (hS : Nonempty (π.Equiv S.toRepresentation)) : S = canonicalModel π ψ hπ := by
  obtain ⟨e⟩ := hS
  let A := (subrepresentationInclusion S).comp e.toIntertwiningMap
  have hAi : Function.Injective A := Subtype.val_injective.comp e.injective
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
  exact hr.symm.trans (embedding_range_eq_canonicalModel π ψ hψ hπ A hAi)

end FiniteGeneralLinear.Whittaker
