module

public import FiniteGeneralLinear.FiniteGroup.Mackey.CoinductionMackeyCellInduction
public import FiniteGeneralLinear.FiniteGroup.Jacquet.SurjectiveJacquetRange

/-!
# Jacquet restriction of a Mackey cell

The double-coset projection remains idempotent after Jacquet restriction.
Its range is equivalent to the Jacquet module of the induced
representation on the conjugate intersection subgroup. This gives the
representation-level Mackey reduction used in the cuspidal-support
comparison, without assuming semisimplicity or a splitting of the quotient.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G H L V : Type*} [Field k] [Group G] [Group H] [Group L]
  [AddCommGroup V] [Module k V]

/-- A Jacquet double-coset piece is the Jacquet module of the induction
from its conjugate intersection subgroup. -/
def coindOrbitJacquetPieceEquiv (φ : H →* G) (hφ : Function.Injective φ)
    (Q : Subgroup G) (ψ : Q →* L) (hψ : Function.Surjective ψ)
    (w : G) (τ : Representation k H V) :
    letI : AddCommGroup (Representation.coindV φ τ) := Module.addCommMonoidToAddCommGroup k
    let AJ := coindOrbitJacquetProjection φ Q ψ hψ τ (DoubleCoset.mk φ.range Q w)
    AJ.range.toRepresentation.Equiv
      (surjectiveJacquet ψ hψ (induced (coindOrbitRightStabilizer φ Q w)
        (τ.comp (coindOrbitStabilizerToSource φ hφ Q w)))) := by
  let : AddCommGroup (Representation.coindV φ τ) := Module.addCommMonoidToAddCommGroup k
  let P := coindOrbitProjection φ Q τ (DoubleCoset.mk φ.range Q w)
  let e₁ := surjectiveJacquetRangeEquiv ψ hψ ((Representation.coind φ τ).comp Q.subtype) P
    (coindOrbitProjection_idempotent φ Q τ (DoubleCoset.mk φ.range Q w))
  let e₂ := surjectiveJacquetEquiv ψ hψ (coindOrbitPieceEquiv φ hφ Q w τ)
  exact e₁.trans e₂

end FiniteGeneralLinear
