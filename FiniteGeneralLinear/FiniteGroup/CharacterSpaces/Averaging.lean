module

public import FiniteGeneralLinear.FiniteGroup.Jacquet.Jacquet
public import Mathlib.Tactic

/-!
# Finite-group averaging

The unnormalized sums in the proof of root exchange (Lemma 2.3).

## References

- Math738Lectures, Chapter 2, “Harmonic analysis for finite groups.”
-/

@[expose] public section

namespace FiniteGeneralLinear

open scoped BigOperators

variable {k G V : Type*} [Field k] [Group G] [Fintype G]
  [AddCommGroup V] [Module k V]

/-- The unnormalized averaging operator. -/
def sumAction (ρ : Representation k G V) : V →ₗ[k] V := ∑ g, ρ g

@[simp]
theorem sumAction_apply (ρ : Representation k G V) (v : V) :
    sumAction ρ v = ∑ g, ρ g v := LinearMap.sum_apply ..

theorem sumAction_mem_invariants (ρ : Representation k G V) (v : V) :
    sumAction ρ v ∈ Representation.invariants ρ := by
  intro g
  change ρ g (sumAction ρ v) = sumAction ρ v
  simp only [sumAction_apply, map_sum, ← Module.End.mul_apply, ← map_mul]
  exact Function.Bijective.sum_comp (Group.mulLeft_bijective g) (fun x => ρ x v)

theorem sumAction_of_invariant (ρ : Representation k G V) {v : V}
    (hv : v ∈ Representation.invariants ρ) :
    sumAction ρ v = (Fintype.card G : k) • v := by
  have h : ∀ g, ρ g v = v := hv
  simp [sumAction_apply, h, Nat.cast_smul_eq_nsmul]

/-- Orthogonality of a nontrivial one-dimensional character. -/
theorem character_sum_eq_zero (χ : G →* k) (hχ : ∃ g, χ g ≠ 1) : ∑ g, χ g = 0 := by
  obtain ⟨g, hg⟩ := hχ
  have h : χ g * (∑ x, χ x) = ∑ x, χ x := by
    simp only [Finset.mul_sum, ← χ.map_mul]
    exact Function.Bijective.sum_comp (Group.mulLeft_bijective g) _
  have hz : (χ g - 1) * (∑ x, χ x) = 0 := by rw [sub_mul, one_mul, h, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hg)

/-- The sum of the group action divided by the group order. It is a projection onto fixed
vectors when that order is invertible; the lemmas below specialize this to characteristic zero. -/
def averagingProjection (ρ : Representation k G V) : V →ₗ[k] V :=
  (Fintype.card G : k)⁻¹ • sumAction ρ

/-- Our sum convention agrees with mathlib's group-algebra averaging map. -/
theorem averagingProjection_eq_averageMap [Invertible (Fintype.card G : k)]
    (ρ : Representation k G V) : averagingProjection ρ = ρ.averageMap := by
  simp [averagingProjection, sumAction, Representation.averageMap, GroupAlgebra.average]

/-- The averaging operator takes values in the invariant subspace in every
characteristic, even if the group order is zero in the coefficient field. -/
theorem averagingProjection_mem (ρ : Representation k G V) (v : V) :
    averagingProjection ρ v ∈ Representation.invariants ρ := by
  change (Fintype.card G : k)⁻¹ • sumAction ρ v ∈ Representation.invariants ρ
  exact (Representation.invariants ρ).smul_mem _ (sumAction_mem_invariants ρ v)

theorem averagingProjection_of_invariant [CharZero k] (ρ : Representation k G V)
    {v : V} (hv : v ∈ Representation.invariants ρ) : averagingProjection ρ v = v := by
  let := invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero :
    (Fintype.card G : k) ≠ 0)
  rw [averagingProjection_eq_averageMap]
  exact ρ.averageMap_id v hv

theorem averagingProjection_idempotent [CharZero k] (ρ : Representation k G V) :
    averagingProjection ρ ∘ₗ averagingProjection ρ = averagingProjection ρ := by
  ext v
  exact averagingProjection_of_invariant ρ (averagingProjection_mem ρ v)

end FiniteGeneralLinear
