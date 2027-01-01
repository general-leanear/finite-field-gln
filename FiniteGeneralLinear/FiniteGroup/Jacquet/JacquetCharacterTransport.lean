module

public import FiniteGeneralLinear.FiniteGroup.Jacquet.ConjugateJacquet

/-! # Transporting one Jacquet character to another by conjugation

When an element normalizes a subgroup and conjugates its characters,
its action is an explicit linear equivalence of their Jacquet spaces.

## References

- Related transport of Jacquet characters: Carmon2023, Theorem 3.15,
and §3.17.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- The forward map is `ρ g`, and the inverse is `ρ g⁻¹`. -/
def jacquetCharacterConjugationEquiv (ρ : Representation k G V) (H : Subgroup G)
    (χ η : Character k H) (g : G)
    (hg : ∀ h : H, g⁻¹ * h.val * g ∈ H)
    (hginv : ∀ h : H, g * h.val * g⁻¹ ∈ H)
    (hc : ∀ h : H, χ ⟨g⁻¹ * h.val * g, hg h⟩ = η h) :
    jacquet ρ H χ ≃ₗ[k] jacquet ρ H η where
  toFun v := ⟨ρ g v.val, fun h => by
    let h' : H := ⟨g⁻¹ * h.val * g, hg h⟩
    have hm : h.val * g = g * h'.val := by dsimp [h']; group
    rw [← Module.End.mul_apply, ← map_mul, hm, map_mul, Module.End.mul_apply,
      v.property h', map_smul]
    exact congrArg (fun a : kˣ => (a : k) • ρ g v.val) (hc h)⟩
  invFun v := ⟨ρ g⁻¹ v.val, fun h => by
    let h' : H := ⟨g * h.val * g⁻¹, hginv h⟩
    have hm : h.val * g⁻¹ = g⁻¹ * h'.val := by dsimp [h']; group
    have hc' : η h' = χ h := (hc h').symm.trans (congrArg χ (Subtype.ext (by
      change g⁻¹ * (g * h.val * g⁻¹) * g = h.val
      group)))
    rw [← Module.End.mul_apply, ← map_mul, hm, map_mul, Module.End.mul_apply,
      v.property h', map_smul, hc']⟩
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

/-- Conjugation transports a Jacquet vector by applying the conjugating group element. -/
@[simp] theorem jacquetCharacterConjugationEquiv_apply
    (ρ : Representation k G V) (H : Subgroup G) (χ η : Character k H) (g : G)
    (hg : ∀ h : H, g⁻¹ * h.val * g ∈ H)
    (hginv : ∀ h : H, g * h.val * g⁻¹ ∈ H)
    (hc : ∀ h : H, χ ⟨g⁻¹ * h.val * g, hg h⟩ = η h) (v : jacquet ρ H χ) :
    (jacquetCharacterConjugationEquiv ρ H χ η g hg hginv hc v).val = ρ g v.val := rfl

end FiniteGeneralLinear
