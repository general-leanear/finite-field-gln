module

public import FiniteGeneralLinear.FiniteGroup.Representations.IntertwiningEquivalences
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorProduct
public import FiniteGeneralLinear.FiniteGroup.Duality.DualFunctors

/-! # Invariant bilinear forms and their intertwiner realizations -/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped TensorProduct

variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Bilinear forms invariant under the simultaneous group action. -/
def invariantBilinearForms (ρ : Representation k G V) (σ : Representation k G W) :
    Submodule k (V →ₗ[k] W →ₗ[k] k) where
  carrier := {T | ∀ g v w, T (ρ g v) (σ g w) = T v w}
  zero_mem' := by intro g v w; rfl
  add_mem' := by
    intro T S hT hS g v w
    change T (ρ g v) (σ g w) + S (ρ g v) (σ g w) = T v w + S v w
    rw [hT g v w, hS g v w]
  smul_mem' := by
    intro c T hT g v w
    change c • T (ρ g v) (σ g w) = c • T v w
    rw [hT g v w]

/-- Currying invariant bilinear forms gives maps to the contragredient representation. -/
def invariantBilinearDualEquiv (ρ : Representation k G V) (σ : Representation k G W) :
    invariantBilinearForms ρ σ ≃ₗ[k] ρ.IntertwiningMap σ.dual where
  toFun T := {
    toLinearMap := T.val
    isIntertwining' g := by
      apply LinearMap.ext
      intro v
      apply LinearMap.ext
      intro w
      change T.val (ρ g v) w = T.val v (σ g⁻¹ w)
      have he := T.property g v (σ g⁻¹ w)
      simpa only [← Module.End.mul_apply, ← σ.map_mul, mul_inv_cancel,
        σ.map_one, Module.End.one_apply] using he }
  invFun A := ⟨A.toLinearMap, by
    intro g v w
    change A (ρ g v) (σ g w) = A v w
    have he := congrArg (fun T : V →ₗ[k] Module.Dual k W => T v (σ g w))
      (A.isIntertwining' g)
    change A (ρ g v) (σ g w) = A v (σ g⁻¹ (σ g w)) at he
    simpa only [← Module.End.mul_apply, ← σ.map_mul, inv_mul_cancel,
      σ.map_one, Module.End.one_apply] using he⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Uncurrying gives the actual invariant functional on the tensor representation. -/
def invariantBilinearTensorEquiv (ρ : Representation k G V) (σ : Representation k G W) :
    invariantBilinearForms ρ σ ≃ₗ[k]
      (ρ.tprod σ).IntertwiningMap (Representation.trivial k G k) where
  toFun T := {
    toLinearMap := TensorProduct.lift T.val
    isIntertwining' g := by
      apply TensorProduct.ext
      apply LinearMap.ext
      intro v
      apply LinearMap.ext
      intro w
      simpa [Representation.tprod] using T.property g v w }
  invFun A := ⟨(TensorProduct.lift.equiv (RingHom.id k) V W k).symm A.toLinearMap, by
    intro g v w
    have he := LinearMap.congr_fun (A.isIntertwining' g) (v ⊗ₜ[k] w)
    simpa [Representation.tprod] using he⟩
  left_inv T := Subtype.ext ((TensorProduct.lift.equiv (RingHom.id k) V W k).symm_apply_apply T.val)
  right_inv A := Representation.IntertwiningMap.ext
    ((TensorProduct.lift.equiv (RingHom.id k) V W k).apply_symm_apply A.toLinearMap)
  map_add' T S := Representation.IntertwiningMap.ext
    ((TensorProduct.lift.equiv (RingHom.id k) V W k).map_add T.val S.val)
  map_smul' c T := Representation.IntertwiningMap.ext
    ((TensorProduct.lift.equiv (RingHom.id k) V W k).map_smul c T.val)

end FiniteGeneralLinear
