module

public import FiniteGeneralLinear.FiniteGroup.Representations.EquivalencePullback

/-!
# Comparing representations through conjugate group maps

When two group maps differ by a fixed inner conjugation, the action of
that conjugating element intertwines their pullbacks. This supplies the
explicit coefficient equivalence when a parabolic change of basis changes
the diagonal Levi action. No semisimplicity or finiteness is required.
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {k G H V : Type*} [Semiring k] [Group G] [Monoid H]
  [AddCommMonoid V] [Module k V]

/-- Pullbacks through conjugate group maps are equivalent by the action
of the inverse conjugating element. -/
def representationCompConjugateEquiv (ρ : Representation k G V)
    (φ ψ : H →* G) (a : G) (h : ∀ x, ψ x = a⁻¹ * φ x * a) :
    Representation.Equiv (ρ.comp φ) (ρ.comp ψ) :=
  Representation.Equiv.mk
    { toLinearMap := ρ a⁻¹
      invFun := ρ a
      left_inv := fun v => by
        change (ρ a * ρ a⁻¹) v = v
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      right_inv := fun v => by
        change (ρ a⁻¹ * ρ a) v = v
        rw [← map_mul, inv_mul_cancel, map_one]
        rfl } (by
    intro x
    change ρ a⁻¹ * ρ (φ x) = ρ (ψ x) * ρ a⁻¹
    rw [← map_mul, ← map_mul, h]
    congr 1
    group)

end FiniteGeneralLinear
