module

public import FiniteGeneralLinear.Whittaker.Models.Bessel
public import FiniteGeneralLinear.Whittaker.Models.Contragredient
public import FiniteGeneralLinear.FiniteGroup.Duality.IrreducibleDuality

/-! # The inverse-transpose transform on irreducible Whittaker models

## References

- Carmon2023, §4.2, Whittaker and contragredient models;
Roditty2010, §2.4, pp. 9–12;
  Math738Lectures, Chapter 6, §“Whittaker model of contragredient”; related property:
  SoudryZelingher2023, §3B2.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F V : Type*} [Field F] [Finite F] {n : ℕ}
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

omit [Finite F] in
theorem dual_irreducible (π : Representation ℂ (GeneralLinear n F) V)
    [Representation.IsIrreducible π] : Representation.IsIrreducible π.dual :=
  FiniteGeneralLinear.dual_irreducible π

/-- The transformed coefficient map, with inverse-transpose action on its source. -/
def tildeModelMap (π : Representation ℂ (GeneralLinear n F) V) (ψ : AddChar F ℂ)
    (ℓ : functionals π ψ) :
    Representation.IntertwiningMap (π.comp inverseTranspose.toMonoidHom) (gelfandGraev (-ψ)) :=
  (tildeRepresentationEquiv ψ).toIntertwiningMap.comp {
    toLinearMap := (modelMap π ψ ℓ).toLinearMap
    isIntertwining' g := (modelMap π ψ ℓ).isIntertwining' (inverseTranspose g) }

omit [Finite F] [Module.Finite ℂ V] in
theorem tildeModelMap_injective (π : Representation ℂ (GeneralLinear n F) V)
    [Representation.IsIrreducible π] (ψ : AddChar F ℂ) (ℓ : functionals π ψ) (hℓ : ℓ ≠ 0) :
    Function.Injective (tildeModelMap π ψ ℓ) :=
  (tildeEquiv ψ).injective.comp (modelMap_injective π ψ hℓ)

/-- The image of the tilde transform is the Whittaker model of the contragredient. -/
theorem tildeModelMap_range (π : Representation ℂ (GeneralLinear n F) V)
    [Representation.IsIrreducible π] (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (hπ : IsGeneric π ψ) (ℓ : functionals π ψ) (hℓ : ℓ ≠ 0) :
    (tildeModelMap π ψ ℓ).range =
      canonicalModel π.dual (-ψ) ((isGeneric_dual_iff π ψ).mpr hπ) := by
  let := dual_irreducible π
  obtain ⟨e⟩ := dual_equiv_inverseTranspose π
  apply canonicalModel_unique π.dual (-ψ) (neg_ne_zero.mpr hψ)
    ((isGeneric_dual_iff π ψ).mpr hπ)
  exact ⟨e.trans (intertwinerRangeEquiv _ (tildeModelMap_injective π ψ ℓ hℓ))⟩

/-- Explicit membership form of the contragredient-model correspondence. -/
theorem tilde_mem_dualModel_iff (π : Representation ℂ (GeneralLinear n F) V)
    [Representation.IsIrreducible π] (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (hπ : IsGeneric π ψ) (ℓ : functionals π ψ) (hℓ : ℓ ≠ 0)
    (W : InducedSpace (upperUnipotent n) (characterRepresentation (character ψ))) :
    tilde ψ W ∈ (canonicalModel π.dual (-ψ) ((isGeneric_dual_iff π ψ).mpr hπ)).toSubmodule ↔
      W ∈ (model π ψ ℓ).toSubmodule := by
  rw [← tildeModelMap_range π ψ hψ hπ ℓ hℓ]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, (tildeEquiv ψ).injective hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, congrArg (tilde ψ) hv⟩

end FiniteGeneralLinear.Whittaker
