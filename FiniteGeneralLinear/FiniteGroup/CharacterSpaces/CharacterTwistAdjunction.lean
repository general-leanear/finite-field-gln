module

public import FiniteGeneralLinear.FiniteGroup.Jacquet.CharacterJacquet

/-! # Moving character twists between source and target -/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Move a character twist from source to target. -/
def characterTwistLeftHomEquiv (ρ : Representation k G V) (σ : Representation k G W)
    (χ : Character k G) :
    (characterTwist ρ χ).IntertwiningMap σ ≃ₗ[k]
      ρ.IntertwiningMap (characterTwist σ χ⁻¹) where
  toFun A := {
    toLinearMap := A.toLinearMap
    isIntertwining' g := by
      ext v
      have he := congrArg (fun w => (χ g : k)⁻¹ • w)
        (Representation.IntertwiningMap.isIntertwining _ _ A g v)
      simpa only [characterTwist_apply, map_smul, smul_smul,
        inv_mul_cancel₀ (χ g).ne_zero, one_smul, LinearMap.comp_apply,
        MonoidHom.inv_apply, Units.val_inv_eq_inv_val,
        Representation.IntertwiningMap.toLinearMap_apply] using he }
  invFun A := {
    toLinearMap := A.toLinearMap
    isIntertwining' g := by
      ext v
      change A ((χ g : k) • ρ g v) = σ g (A v)
      rw [map_smul, A.isIntertwining]
      simp only [characterTwist_apply, MonoidHom.inv_apply, Units.val_inv_eq_inv_val,
        smul_smul, mul_inv_cancel₀ (χ g).ne_zero, one_smul] }
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end FiniteGeneralLinear
