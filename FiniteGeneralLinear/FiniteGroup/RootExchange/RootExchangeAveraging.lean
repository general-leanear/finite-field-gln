module

public import FiniteGeneralLinear.FiniteGroup.RootExchange.RootExchangeJacquet

/-! # The value of the Jacquet root-exchange map

## References

- Related root-exchange averaging: Carmon2023, Theorem 6.18 and its
proof; CarmonZelingher2026,
  §3.3.2, proof of Theorem 3.19.
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {k G V : Type*} [Field k] [CharZero k] [Group G]
  [AddCommGroup V] [Module k V]
  (ρ : Representation k G V) (C X Y : Subgroup G) (χ : Character k C)
  [Fintype X] [Fintype Y]
  (hX : ∀ x : X, PreservesCharacter C χ x)
  (hY : ∀ y : Y, PreservesCharacter C χ y)

/-- The root-exchange map is the unnormalized sum of the action over the exchanged root
subgroup. -/
theorem rootExchangeJacquet_apply (c : X →* Y →* kˣ)
    (hc : ∀ (x : X) (y : Y), ∃ z : C,
      (y : G)⁻¹ * (x : G)⁻¹ * y * x = z ∧ χ z = c x y)
    (hndX : LeftNondegenerate c) (hndY : LeftNondegenerate (reversePairing c))
    (v : jointJacquet ρ C χ Y) :
    (rootExchangeJacquet ρ C X Y χ hX hY c hc hndX hndY v).val =
      ∑ x : X, ρ x.val v.val := by
  change (sumAction (jacquetRepresentation ρ C X χ hX) ⟨v.val, v.property.1⟩).val = _
  simp [sumAction_apply, jacquetRepresentation]

end FiniteGeneralLinear
