module

public import Mathlib.RepresentationTheory.Intertwining

/-!
# Comparing representations through elementwise lifts

An equivalence after pullback along one homomorphism can also identify a
second pullback when its group elements have lifts with the prescribed
action. A group-homomorphic choice of lifts is unnecessary. Keeping this
linear-algebra argument separate also avoids repeatedly reducing large
concrete equivalences of invariant spaces in applications.
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {k G H L V W : Type*} [CommSemiring k] [Monoid G] [Monoid H] [Monoid L]
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

/-- An equivalence of one pullback identifies another pullback if each
element has a lift with the required target action. -/
def representationCompEquivOfLifts (ψ : G →* L) (α : H →* L)
    (δ : Representation k L V) (τ : Representation k G W) (ρ : Representation k H W)
    (e : Representation.Equiv (δ.comp ψ) τ)
    (hlift : ∀ h, ∃ g, ψ g = α h ∧ τ g = ρ h) :
    Representation.Equiv (δ.comp α) ρ :=
  Representation.Equiv.mk e.toLinearEquiv (by
    intro h
    obtain ⟨g, hg, hτ⟩ := hlift h
    change e.toLinearMap.comp (δ (α h)) = (ρ h).comp e.toLinearMap
    rw [← hg, ← hτ]
    exact e.isIntertwining' g)

end FiniteGeneralLinear
