module

public import FiniteGeneralLinear.FiniteGroup.Induction.Induction

/-!
# Unbundled coinduction reciprocity

Frobenius reciprocity for an arbitrary homomorphism, with independently varying
universes for the groups and representation spaces.
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {k H G V W : Type*} [CommRing k] [Group H] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Evaluation at the identity and equivariant extension are inverse linear maps. -/
def coindHomEquiv (φ : H →* G) (ρ : Representation k G V) (σ : Representation k H W) :
    ρ.IntertwiningMap (Representation.coind φ σ) ≃ₗ[k]
      Representation.IntertwiningMap (ρ.comp φ) σ where
  toFun A :=
    { toLinearMap :=
        { toFun v := (A v).val 1
          map_add' := by intros; simp
          map_smul' := by intros; simp }
      isIntertwining' h := by
        ext v
        change (A (ρ (φ h) v)).val 1 = σ h ((A v).val 1)
        rw [A.isIntertwining]
        change (A v).val (1 * φ h) = _
        simpa using (A v).property h 1 }
  invFun A :=
    { toLinearMap :=
        { toFun v := ⟨fun g => A (ρ g v), by
            intro h g
            change A (ρ (φ h * g) v) = σ h (A (ρ g v))
            rw [map_mul, Module.End.mul_apply]
            exact congrArg (fun f : V →ₗ[k] W => f (ρ g v)) (A.isIntertwining' h)⟩
          map_add' := by intros; ext g; simp
          map_smul' := by intros; ext g; simp }
      isIntertwining' g := by ext v x; change A (ρ x (ρ g v)) = A (ρ (x * g) v); simp }
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
  left_inv A := by
    ext v g
    change (A (ρ g v)).val 1 = (A v).val g
    rw [A.isIntertwining]
    change (A v).val (1 * g) = _
    rw [one_mul]
  right_inv A := by
    ext v
    change A (ρ 1 v) = A v
    simp

end FiniteGeneralLinear
