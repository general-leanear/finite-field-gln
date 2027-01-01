module

public import FiniteGeneralLinear.FiniteGroup.Jacquet.JacquetAdjunction

/-!
# Jacquet adjunction when the kernel order is invertible

For a split quotient, normalized averaging over the kernel gives the
adjunction between its invariant-space representation and inflation. Only
the order of the kernel needs to be nonzero in the coefficient field; the
ambient group order may be zero. This is the form used for parabolic
induction in nondefining characteristic.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped BigOperators

variable {k P L V W : Type*} [Field k] [Group P] [Group L]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Averaging fixes an invariant vector when the subgroup order is nonzero. -/
theorem modularAveragingToInvariants_subtype (ρ : Representation k P V)
    (N : Subgroup P) [Fintype N] (hcard : (Fintype.card N : k) ≠ 0)
    (v : Representation.invariants (ρ.comp N.subtype)) :
    averagingToInvariants ρ N v = v := by
  apply Subtype.ext
  change (Fintype.card N : k)⁻¹ • sumAction (ρ.comp N.subtype) v.val = v.val
  rw [sumAction_of_invariant _ v.property, smul_smul, inv_mul_cancel₀ hcard, one_smul]

/-- Jacquet adjunction for a split quotient whose kernel order is nonzero in
the coefficient field. -/
def modularSplitJacquetAdjunction (φ : P →* L) (s : L →* P) (hs : ∀ l, φ (s l) = l)
    [Fintype φ.ker] (hcard : (Fintype.card φ.ker : k) ≠ 0)
    (ρ : Representation k P V) (σ : Representation k L W) :
    Representation.IntertwiningMap ρ (σ.comp φ) ≃ₗ[k]
      Representation.IntertwiningMap (splitJacquet φ s ρ) σ where
  toFun := splitJacquetRestrict φ s hs ρ σ
  invFun := splitJacquetExtend φ s hs ρ σ
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
  left_inv A := by
    apply Representation.IntertwiningMap.ext
    ext v
    change A (averagingProjection (ρ.comp φ.ker.subtype) v) = A v
    have hA (u : φ.ker) : A (ρ u.val v) = A v := by
      rw [A.isIntertwining]
      change σ (φ u.val) (A v) = A v
      rw [u.property, σ.map_one]
      rfl
    simp only [averagingProjection, LinearMap.smul_apply, sumAction_apply, map_smul,
      map_sum, MonoidHom.comp_apply, Subgroup.subtype_apply, hA, Finset.sum_const,
      Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  right_inv B := by
    apply Representation.IntertwiningMap.ext
    ext v
    change B (averagingToInvariants ρ φ.ker v) = B v
    rw [modularAveragingToInvariants_subtype ρ φ.ker hcard]

end FiniteGeneralLinear
