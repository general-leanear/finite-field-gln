module

public import FiniteGeneralLinear.FiniteGroup.Constituents.Constituents

/-! # Restricting a functional along a nonzero intertwiner

A functional nonzero on every nonzero invariant subspace remains
nonzero after composition with any nonzero intertwiner. The proof uses
the invariant range and does not require irreducibility of the source.

## References

- Related restriction of induced representations: Carmon2023, §2.1,
Theorems 2.5–2.7; Theorem
  3.15; Moshe2008, Chapter 6, restriction to mirabolic subgroups.
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {K G V W : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {ρ : Representation K G V} {σ : Representation K G W}

/-- A functional nonzero on every nonzero invariant subspace stays nonzero after composition
with a nonzero intertwiner. -/
theorem functional_comp_intertwiner_ne_zero (φ : Module.Dual K W)
    (hφ : ∀ S : Subrepresentation σ, S ≠ ⊥ → φ.comp S.toSubmodule.subtype ≠ 0)
    (A : ρ.IntertwiningMap σ) (hA : A ≠ 0) : φ.comp A.toLinearMap ≠ 0 := by
  have hr : A.range ≠ ⊥ := by
    intro hz
    apply hA
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    have hv : A v ∈ A.range := ⟨v, rfl⟩
    rw [hz] at hv
    exact hv
  intro hz
  apply hφ A.range hr
  apply LinearMap.ext
  intro w
  obtain ⟨v, hv⟩ := w.property
  change φ w.val = 0
  rw [← hv]
  exact congrArg (fun L : Module.Dual K V => L v) hz

end FiniteGeneralLinear
