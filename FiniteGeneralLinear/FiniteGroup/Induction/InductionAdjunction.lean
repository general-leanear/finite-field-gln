module

public import FiniteGeneralLinear.FiniteGroup.Mackey.Mackey

/-! # Induction as a left adjoint for finite groups -/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V W : Type*} [Field k] [CharZero k] [Group G] [Fintype G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (H : Subgroup G) [Fintype H] (σ : Representation k H V) (ρ : Representation k G W)

/-- Extend an intertwiner by summing translates of its values. -/
def inductionLeftExtend (B : σ.IntertwiningMap (ρ.comp H.subtype)) :
    (induced H σ).IntertwiningMap ρ where
  toLinearMap := {
    toFun f := (Fintype.card H : k)⁻¹ • ∑ g : G, ρ g⁻¹ (B (f.val g))
    map_add' _ _ := by simp [map_add, Finset.sum_add_distrib, smul_add]
    map_smul' a f := by simp [map_smul, ← Finset.smul_sum, smul_comm a] }
  isIntertwining' g := by
    ext f
    change (Fintype.card H : k)⁻¹ • ∑ x : G, ρ x⁻¹ (B (f.val (x * g))) =
      ρ g ((Fintype.card H : k)⁻¹ • ∑ x : G, ρ x⁻¹ (B (f.val x)))
    rw [map_smul, map_sum]
    congr 1
    rw [← Equiv.sum_comp (Equiv.mulRight g⁻¹)]
    apply Finset.sum_congr rfl
    intro x _
    change ρ (x * g⁻¹)⁻¹ (B (f.val (x * g⁻¹ * g))) = _
    simp [mul_assoc]

/-- Frobenius reciprocity with induction on the left. -/
def inductionLeftAdjunction :
    (induced H σ).IntertwiningMap ρ ≃ₗ[k]
      σ.IntertwiningMap (ρ.comp H.subtype) where
  toFun A := {
    toLinearMap := A.toLinearMap.comp (inductionDelta σ)
    isIntertwining' h := by
      ext v
      change A (inductionDelta σ (σ h v)) = ρ h.val (A (inductionDelta σ v))
      rw [inductionDelta_translate, A.isIntertwining] }
  invFun := inductionLeftExtend H σ ρ
  left_inv A := by
    apply Representation.IntertwiningMap.ext
    ext f
    change (Fintype.card H : k)⁻¹ •
      ∑ g : G, ρ g⁻¹ (A (inductionDelta σ (f.val g))) = A f
    simp_rw [← A.isIntertwining]
    rw [← map_sum, induction_reconstruction, map_smul, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
  right_inv B := by
    classical
    apply Representation.IntertwiningMap.ext
    ext v
    change (Fintype.card H : k)⁻¹ •
      ∑ g : G, ρ g⁻¹ (B ((inductionDelta σ v).val g)) = B v
    have he (g : G) : ρ g⁻¹ (B ((inductionDelta σ v).val g)) =
        if g ∈ H then B v else 0 := by
      by_cases hg : g ∈ H
      · rw [ite_eq_left hg, inductionDelta_apply_mem σ v (⟨g, hg⟩ : H), B.isIntertwining]
        change ρ g⁻¹ (ρ g (B v)) = B v
        rw [← Module.End.mul_apply, ← ρ.map_mul, inv_mul_cancel, ρ.map_one]
        rfl
      · simp [hg, inductionDelta_apply_not_mem]
    simp_rw [he]
    rw [Finset.sum_ite]
    simp only [Finset.sum_const, smul_zero, add_zero]
    rw [← Fintype.card_subtype, ← Nat.cast_smul_eq_nsmul k, smul_smul]
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end FiniteGeneralLinear
