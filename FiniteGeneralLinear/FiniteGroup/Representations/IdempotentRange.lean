module

public import FiniteGeneralLinear.FiniteGroup.Constituents.Constituents
public import FiniteGeneralLinear.FiniteGroup.Representations.IdempotentTrace

/-! # Irreducible ranges of idempotent intertwiners

If every endomorphism acts by a scalar on the left ideal of a nonzero
idempotent, its range is irreducible and occurs with multiplicity one.
The proof extends intertwiners from the range using the idempotent, then
applies the finite-group endomorphism criterion.

## References

- Carmon2023, proof of Corollary 5.27 and Theorem 5.28.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {K G V W : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- An intertwiner with its target restricted to its invariant range. -/
def intertwinerRangeMap {ρ : Representation K G V} {σ : Representation K G W}
    (A : ρ.IntertwiningMap σ) : ρ.IntertwiningMap A.range.toRepresentation where
  toLinearMap := A.toLinearMap.rangeRestrict
  isIntertwining' g := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact congrArg (fun L : V →ₗ[K] W => L v) (A.isIntertwining' g)

/-- An idempotent fixes every vector in its range. -/
theorem idempotent_apply_range {ρ : Representation K G V}
    (P : ρ.IntertwiningMap ρ) (hP : P * P = P) (v : P.range.toSubmodule) : P v.val = v.val := by
  obtain ⟨w, hw⟩ := v.property
  rw [← hw]
  exact congrArg (fun A : ρ.IntertwiningMap ρ => A w) hP

/-- The range restriction of an idempotent retracts the inclusion. -/
theorem rangeMap_apply_range {ρ : Representation K G V}
    (P : ρ.IntertwiningMap ρ) (hP : P * P = P) (v : P.range.toSubmodule) :
    intertwinerRangeMap P v.val = v := by
  apply Subtype.ext
  exact idempotent_apply_range P hP v

variable [Finite G] [CharZero K]

/-- A one-dimensional left ideal gives an irreducible range. -/
theorem irreducible_range_of_scalar_left_ideal (ρ : Representation K G V)
    (P : ρ.IntertwiningMap ρ) (hP : P * P = P) (hP₀ : P ≠ 0)
    (hscalar : ∀ A : ρ.IntertwiningMap ρ, ∃ a : K, A * P = a • P) :
    Representation.IsIrreducible P.range.toRepresentation := by
  have hrange : P.range.toSubmodule ≠ ⊥ := by
    intro hz
    apply hP₀
    apply Representation.IntertwiningMap.ext
    apply LinearMap.range_eq_bot.mp
    exact hz
  let := Submodule.nontrivial_iff_ne_bot.mpr hrange
  have hone : (1 : P.range.toRepresentation.IntertwiningMap P.range.toRepresentation) ≠ 0 :=
    by
      intro hz
      obtain ⟨v, hv⟩ := exists_ne (0 : P.range.toSubmodule)
      exact hv (congrArg (fun A : P.range.toRepresentation.IntertwiningMap
        P.range.toRepresentation => A v) hz)
  apply irreducible_of_finrank_end_eq_one
  apply (finrank_eq_one_iff_of_ne_zero' 1 hone).mpr
  intro f
  let A := (subrepresentationInclusion P.range).comp (f.comp (intertwinerRangeMap P))
  obtain ⟨a, ha⟩ := hscalar A
  refine ⟨a, ?_⟩
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  have he := congrArg (fun B : ρ.IntertwiningMap ρ => B v.val) ha
  change (f (intertwinerRangeMap P (P v.val))).val = a • P v.val at he
  rw [idempotent_apply_range P hP v, rangeMap_apply_range P hP v] at he
  exact he.symm

/-- The irreducible range of a scalar left ideal occurs exactly once. -/
theorem finrank_range_hom_of_scalar_left_ideal (ρ : Representation K G V)
    (P : ρ.IntertwiningMap ρ) (hP : P * P = P) (hP₀ : P ≠ 0)
    (hscalar : ∀ A : ρ.IntertwiningMap ρ, ∃ a : K, A * P = a • P) :
    Module.finrank K (P.range.toRepresentation.IntertwiningMap ρ) = 1 := by
  let := irreducible_range_of_scalar_left_ideal ρ P hP hP₀ hscalar
  have hi : subrepresentationInclusion P.range ≠ 0 := subrepresentationInclusion_ne_zero ρ _
  apply (finrank_eq_one_iff_of_ne_zero' (subrepresentationInclusion P.range) hi).mpr
  intro f
  let A := f.comp (intertwinerRangeMap P)
  obtain ⟨a, ha⟩ := hscalar A
  refine ⟨a, ?_⟩
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  have he := congrArg (fun B : ρ.IntertwiningMap ρ => B v.val) ha
  change f (intertwinerRangeMap P (P v.val)) = a • P v.val at he
  rw [idempotent_apply_range P hP v, rangeMap_apply_range P hP v] at he
  exact he.symm

end FiniteGeneralLinear
