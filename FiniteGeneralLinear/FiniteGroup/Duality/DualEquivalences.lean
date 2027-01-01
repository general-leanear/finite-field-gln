module

public import FiniteGeneralLinear.FiniteGroup.Duality.DualSubrepresentations
public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterSpaces

/-!
# Actual equivalences on contragredient representations

The dual of an equivariant linear equivalence is again equivariant, with
its direction reversed. Evaluation at one identifies the dual of a
character representation with its inverse character. Both constructions
are valid in arbitrary characteristic and require no semisimplicity.
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Dualize an actual representation equivalence, reversing its direction. -/
def representationDualEquiv {ρ : Representation k G V} {σ : Representation k G W}
    (e : ρ.Equiv σ) : σ.dual.Equiv ρ.dual :=
  Representation.Equiv.mk e.toLinearEquiv.dualMap
    (intertwiningDualMap e.toIntertwiningMap).isIntertwining'

/-- Evaluation at one identifies the dual of a character line with the
line carrying the inverse character. -/
def characterRepresentationDualEquiv (χ : Character k G) :
    (characterRepresentation χ).dual.Equiv (characterRepresentation χ⁻¹) :=
  Representation.Equiv.mk (LinearMap.ringLmapEquivSelf k k k) (by
    intro g
    apply LinearMap.ext
    intro φ
    change φ ((χ g⁻¹ : k) • (1 : k)) = (χ⁻¹ g : k) • φ 1
    rw [map_smul]
    simp)

end FiniteGeneralLinear
