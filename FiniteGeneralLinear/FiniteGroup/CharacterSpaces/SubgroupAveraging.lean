module

public import FiniteGeneralLinear.FiniteGroup.Representations.Basic

/-! # A normalizer commutes with the sum over a finite subgroup

## References

- Related subgroup averaging and reciprocity: Carmon2023, §2.1,
Theorem 2.5; Math738Lectures,
  Chapter 2, “Harmonic analysis for finite groups.”
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {k G V : Type*} [CommRing k] [Group G]
  [AddCommGroup V] [Module k V]

/-- A normalizer element commutes with averaging over the normalized subgroup. -/
theorem sum_subgroup_normalizer (ρ : Representation k G V) (H : Subgroup G) [Fintype H]
    (g : G) (e : H ≃* H) (he : ∀ h : H, h.val * g = g * (e h).val) (v : V) :
    ρ g (∑ h : H, ρ h.val v) = ∑ h : H, ρ h.val (ρ g v) := by
  symm
  calc
    ∑ h : H, ρ h.val (ρ g v) = ∑ h : H, ρ g (ρ (e h).val v) := by
      apply Finset.sum_congr rfl
      intro h _
      rw [← Module.End.mul_apply, ← ρ.map_mul, he,
        ρ.map_mul, Module.End.mul_apply]
    _ = ρ g (∑ h : H, ρ (e h).val v) := (map_sum _ _ _).symm
    _ = ρ g (∑ h : H, ρ h.val v) :=
      congrArg (ρ g) (Equiv.sum_comp e.toEquiv (fun h : H => ρ h.val v))

end FiniteGeneralLinear
