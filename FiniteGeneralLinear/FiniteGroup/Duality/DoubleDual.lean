module

public import FiniteGeneralLinear.FiniteGroup.Characters.CharacterEquivalence
public import FiniteGeneralLinear.FiniteGroup.Duality.DualFunctors
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Equivalence with the double contragredient -/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V : Type*} [Field k]
  [Group G] [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- Evaluation identifies a finite-dimensional representation with its
double contragredient over any coefficient field. -/
def doubleDualEquiv (ρ : Representation k G V) : ρ.dual.dual.Equiv ρ := by
  refine (Representation.Equiv.mk (Module.evalEquiv k V) ?_).symm
  intro g
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro φ
  change φ (ρ g v) = φ (ρ g⁻¹⁻¹ v)
  rw [inv_inv]

end FiniteGeneralLinear
