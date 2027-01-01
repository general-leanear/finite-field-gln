module

public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterLineModel

/-! # Restricting one-dimensional representations

A nonzero character functional on a one-dimensional representation is
injective. Consequently it determines the action of the whole subgroup.

## References

- Related degree-one representations: Carmon2023, §2.1,
representation-theory preliminaries;
  §3.17, cuspidality of degree-one representations.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {K G V : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [Module.Finite K V]

omit [Module.Finite K V] in
theorem linearFunctional_injective_of_finrank_one
    (hd : Module.finrank K V = 1) (ℓ : V →ₗ[K] K) (hℓ : ℓ ≠ 0) :
    Function.Injective ℓ := by
  obtain ⟨v, hv⟩ : ∃ v, ℓ v ≠ 0 := by
    by_contra! h
    exact hℓ (LinearMap.ext h)
  have hv0 : v ≠ 0 := fun h => hv (h ▸ ℓ.map_zero)
  apply (LinearMap.ker_eq_bot).mp
  rw [LinearMap.ker_eq_bot']
  intro w hw
  obtain ⟨a, rfl⟩ := (finrank_eq_one_iff_of_nonzero' v hv0).mp hd w
  rw [map_smul, smul_eq_mul] at hw
  rw [(mul_eq_zero.mp hw).resolve_right hv, zero_smul]

omit [Module.Finite K V] in
theorem action_eq_scalar_of_characterFunctional
    (ρ : Representation K G V) (H : Subgroup G) (χ : Character K H)
    (hd : Module.finrank K V = 1)
    (ℓ : CharacterFunctionals ρ H χ) (hℓ : ℓ ≠ 0) (h : H) :
    ρ h.val = (χ h : K) • (1 : Module.End K V) := by
  have hinj := linearFunctional_injective_of_finrank_one hd ℓ.toLinearMap
    (fun hz => hℓ (Representation.IntertwiningMap.ext hz))
  apply LinearMap.ext
  intro v
  apply hinj
  exact (Representation.IntertwiningMap.isIntertwining _ _ ℓ h v).trans
    (ℓ.toLinearMap.map_smul (χ h : K) v).symm

end FiniteGeneralLinear
