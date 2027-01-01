module

public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterSpaces

/-! # Transport of character eigenspaces by conjugation -/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- Conjugating the subgroup and its character transports the eigenspace. -/
def characterSpaceConjugation (ρ : Representation k G V) (H : Subgroup G)
    (χ : Character k H) (g : G) (e : H ≃* H)
    (he : ∀ h : H, h.val * g = g * (e h).val) :
    characterSpace (ρ.comp H.subtype) χ ≃ₗ[k]
      characterSpace (ρ.comp H.subtype) (χ.comp e.toMonoidHom) where
  toFun v := ⟨ρ g v.val, (mem_characterSpace _ _ _).mpr (fun h => by
    change ρ h.val (ρ g v.val) = (χ (e h) : k) • ρ g v.val
    rw [← Module.End.mul_apply, ← map_mul, he, map_mul, Module.End.mul_apply]
    have hv := (mem_characterSpace _ _ _).mp v.property (e h)
    change ρ (e h).val v.val = (χ (e h) : k) • v.val at hv
    rw [hv, map_smul])⟩
  invFun v := ⟨ρ g⁻¹ v.val, (mem_characterSpace _ _ _).mpr (fun h => by
    have hi : h.val * g⁻¹ = g⁻¹ * (e.symm h).val := by
      have hh := he (e.symm h)
      simp only [e.apply_symm_apply] at hh
      calc
        h.val * g⁻¹ = g⁻¹ * (g * h.val) * g⁻¹ := by group
        _ = g⁻¹ * ((e.symm h).val * g) * g⁻¹ := by rw [hh]
        _ = g⁻¹ * (e.symm h).val := by group
    change ρ h.val (ρ g⁻¹ v.val) = (χ h : k) • ρ g⁻¹ v.val
    rw [← Module.End.mul_apply, ← map_mul, hi, map_mul, Module.End.mul_apply]
    have hv := (mem_characterSpace _ _ _).mp v.property (e.symm h)
    change ρ (e.symm h).val v.val = (χ (e (e.symm h)) : k) • v.val at hv
    rw [e.apply_symm_apply] at hv
    rw [hv, map_smul])⟩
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
