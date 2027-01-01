module

public import FiniteGeneralLinear.ParabolicInduction.InducingData.IrreducibleDegreeTransport
public import Mathlib.RepresentationTheory.Rep.Basic

/-! # Equality transport for bundled general-linear representations

## References

- Related degree reindexing for the branching calculation in
Carmon2023, §5.1, equations
  (5.1)–(5.2); the representation-theoretic induction statements are Lemmas 5.2–5.4.
-/

@[expose] public section

noncomputable section

universe u v w

namespace FiniteGeneralLinear

variable {F : Type u} {K : Type v} [Field F] [Field K] {a b : ℕ}

/-- Transport a bundled general-linear representation across an equality of ambient degrees. -/
def generalLinearRepDegreeEquiv (h : a = b) :
    Rep.{w} K (GeneralLinear a F) ≃ Rep.{w} K (GeneralLinear b F) := by
  subst b
  exact Equiv.refl _

theorem generalLinearRepDegreeEquiv_heq (h : a = b)
    (σ : Rep.{w} K (GeneralLinear a F)) :
    HEq (generalLinearRepDegreeEquiv h σ) σ := by
  subst b
  rfl

theorem generalLinearRepDegreeEquiv_character (h : a = b)
    (σ : Rep.{w} K (GeneralLinear a F)) :
    (generalLinearRepDegreeEquiv h σ).ρ.character =
      Representation.character (σ.ρ.comp (generalLinearCongr h.symm).toMonoidHom) := by
  subst b
  rfl

/-- Pulling back a character equality and then relabeling the final degree is compatible. -/
theorem representation_character_degree_transport_congr {c : ℕ}
    (hab : a = b) (hbc : b = c)
    (σ : Rep.{w} K (GeneralLinear a F)) (τ : Rep.{w} K (GeneralLinear b F))
    (hchar : Representation.character
      (σ.ρ.comp (generalLinearCongr hab.symm).toMonoidHom) = τ.ρ.character) :
    (generalLinearRepDegreeEquiv (hab.trans hbc) σ).ρ.character =
      (generalLinearRepDegreeEquiv hbc τ).ρ.character := by
  subst b
  subst c
  exact hchar

instance generalLinearRepDegreeEquiv_finite (h : a = b)
    (σ : Rep.{w} K (GeneralLinear a F)) [Module.Finite K σ] :
    Module.Finite K (generalLinearRepDegreeEquiv h σ) := by
  subst b
  exact inferInstanceAs (Module.Finite K σ)

/-- Relabeling an irreducible class and its containing representation preserves multiplicity. -/
theorem multiplicity_class_rep_heq
    (η : IrreducibleCharacter K (GeneralLinear a F))
    (ζ : IrreducibleCharacter K (GeneralLinear b F))
    (σ : Rep.{w} K (GeneralLinear a F)) (τ : Rep.{w} K (GeneralLinear b F))
    (hη : (⟨a, η⟩ : GeneralLinearIrreducible F K) = ⟨b, ζ⟩) (hσ : HEq σ τ) :
    multiplicity η σ.ρ = multiplicity ζ τ.ρ := by
  obtain ⟨hab, he⟩ := Sigma.mk.inj hη
  subst b
  have he' : η = ζ := eq_of_heq he
  subst ζ
  have hσ' : σ = τ := eq_of_heq hσ
  subst τ
  rfl

end FiniteGeneralLinear
