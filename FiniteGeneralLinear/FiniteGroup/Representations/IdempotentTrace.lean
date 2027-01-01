module

public import FiniteGeneralLinear.FiniteGroup.Representations.Basic
public import Mathlib.LinearAlgebra.Trace

/-! # The trace of an idempotent intertwiner

The range and kernel of an idempotent split the ambient representation.
Its trace is therefore the dimension of its invariant range. The carrier
only needs an additive commutative monoid, matching coinduction's native API.

## References

- Carmon2023, proof of Theorem 5.28, the dimension calculation for
the projections.
-/

@[expose] public section

namespace FiniteGeneralLinear
variable {K G V : Type*} [Field K] [Group G] [AddCommMonoid V] [Module K V]
  [Module.Finite K V]

/-- An idempotent intertwiner has trace equal to the dimension of its range. -/
theorem trace_idempotent_intertwiner {ρ : Representation K G V}
    (P : ρ.IntertwiningMap ρ) (hP : P * P = P) :
    LinearMap.trace K V P.toLinearMap =
      (Module.finrank K (LinearMap.range P.toLinearMap) : K) := by
  let := Module.addCommMonoidToAddCommGroup K (M := V)
  have hp : IsIdempotentElem P.toLinearMap := by
    change (P * P).toLinearMap = _
    rw [hP]
  exact (LinearMap.IsIdempotentElem.isProj_range _ hp).trace

end FiniteGeneralLinear
