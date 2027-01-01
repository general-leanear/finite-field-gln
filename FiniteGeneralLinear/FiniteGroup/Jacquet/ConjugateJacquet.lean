module

public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterSpaces
public import Mathlib.Tactic.Group

/-! # Transporting a Jacquet space to a conjugate subgroup -/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- Conjugation by `g` identifies the inverse image of `H` under conjugation with `H` itself. -/
def conjugateSubgroupEquiv (H : Subgroup G) (g : G) :
    H.comap (MulAut.conj g).toMonoidHom ≃* H where
  toFun h := ⟨g * h.val * g⁻¹, h.property⟩
  invFun h := ⟨g⁻¹ * h.val * g, by
    change g * (g⁻¹ * h.val * g) * g⁻¹ ∈ H
    have he : g * (g⁻¹ * h.val * g) * g⁻¹ = h.val := by group
    rw [he]
    exact h.property⟩
  left_inv h := by
    apply Subtype.ext
    change g⁻¹ * (g * h.val * g⁻¹) * g = h.val
    group
  right_inv h := by
    apply Subtype.ext
    change g * (g⁻¹ * h.val * g) * g⁻¹ = h.val
    group
  map_mul' h a := by
    apply Subtype.ext
    change g * (h.val * a.val) * g⁻¹ = (g * h.val * g⁻¹) * (g * a.val * g⁻¹)
    group

/-- Transport a subgroup character along conjugation by `g`. -/
def conjugateCharacter (H : Subgroup G) (χ : Character k H) (g : G) :
    Character k (H.comap (MulAut.conj g).toMonoidHom) :=
  χ.comp (conjugateSubgroupEquiv H g).toMonoidHom

/-- The concrete transport is application of `ρ g`; its inverse is `ρ g⁻¹`. -/
def conjugateJacquetEquiv (ρ : Representation k G V) (H : Subgroup G)
    (χ : Character k H) (g : G) :
    jacquet ρ (H.comap (MulAut.conj g).toMonoidHom) (conjugateCharacter H χ g) ≃ₗ[k]
      jacquet ρ H χ where
  toFun v := ⟨ρ g v.val, fun h => by
    let h' := (conjugateSubgroupEquiv H g).symm h
    have hm : h.val * g = g * h'.val := by
      change h.val * g = g * (g⁻¹ * h.val * g)
      group
    rw [← Module.End.mul_apply, ← map_mul, hm, map_mul, Module.End.mul_apply,
      v.property h', map_smul]
    have hc : conjugateCharacter H χ g h' = χ h :=
      congrArg χ ((conjugateSubgroupEquiv H g).apply_symm_apply h)
    rw [hc]⟩
  invFun v := ⟨ρ g⁻¹ v.val, fun h => by
    let h' := conjugateSubgroupEquiv H g h
    have hm : h.val * g⁻¹ = g⁻¹ * h'.val := by
      change h.val * g⁻¹ = g⁻¹ * (g * h.val * g⁻¹)
      group
    rw [← Module.End.mul_apply, ← map_mul, hm, map_mul, Module.End.mul_apply,
      v.property h', map_smul]
    rfl⟩
  left_inv v := by
    apply Subtype.ext
    change ρ g⁻¹ (ρ g v.val) = v.val
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  right_inv v := by
    apply Subtype.ext
    change ρ g (ρ g⁻¹ v.val) = v.val
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  map_add' v w := Subtype.ext (map_add (ρ g) v.val w.val)
  map_smul' a v := Subtype.ext ((ρ g).map_smul a v.val)

end FiniteGeneralLinear
