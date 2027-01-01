module

public import FiniteGeneralLinear.FiniteGroup.Representations.Basic
public import Mathlib.RepresentationTheory.Subrepresentation

/-! # Factoring fixed intertwiners through invariant ranges

An endomorphism fixing an intertwiner lets that map take values in its
invariant range. The factorization preserves injectivity and uses no
semisimplicity assumption.
-/

@[expose] public section
namespace FiniteGeneralLinear
variable {K G V W : Type*} [Field K] [Monoid G]
  [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]
  {ρ : Representation K G V} {σ : Representation K G W}

/-- An intertwiner fixed by an endomorphism factors through its invariant range. -/
def intertwinerToFixedRange (P : σ.IntertwiningMap σ)
    (ι : ρ.IntertwiningMap σ) (hfix : P.comp ι = ι) :
    ρ.IntertwiningMap P.range.toRepresentation where
  toLinearMap := ι.toLinearMap.codRestrict P.range.toSubmodule (fun v =>
    ⟨ι v, congrArg (fun A : ρ.IntertwiningMap σ => A v) hfix⟩)
  isIntertwining' g := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact congrArg (fun L : V →ₗ[K] W => L v) (ι.isIntertwining' g)

/-- Restricting the target of an injective intertwiner preserves injectivity. -/
theorem intertwinerToFixedRange_injective (P : σ.IntertwiningMap σ)
    (ι : ρ.IntertwiningMap σ) (hfix : P.comp ι = ι) (hι : Function.Injective ι) :
    Function.Injective (intertwinerToFixedRange P ι hfix) := by
  intro v w h
  exact hι (congrArg Subtype.val h)

end FiniteGeneralLinear
