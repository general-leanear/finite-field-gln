module

public import FiniteGeneralLinear.FiniteGroup.Duality.CharacterDual
public import FiniteGeneralLinear.Modular.Jacquet.ModularJacquetVanishing

/-!
# Vanishing of dual fixed vectors in nondefining characteristic

An invariant vector in the contragredient is an invariant functional.
When the subgroup order is invertible, averaging shows that such a
functional vanishes if the original representation has no fixed vectors.
The ambient group order is unrestricted.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V]

/-- A character twist trivial on a subgroup does not change its fixed
vectors. -/
theorem jacquet_trivial_characterTwist_eq (ρ : Representation k G V)
    (H : Subgroup G) (χ : Character k G) (hχ : ∀ h : H, χ h.val = 1) :
    jacquet (characterTwist ρ χ) H 1 = jacquet ρ H 1 := by
  ext v
  simp only [mem_jacquet, MonoidHom.one_apply, Units.val_one, one_smul]
  constructor <;> intro hv h
  · have hh := hv h
    simpa [characterTwist_apply, hχ h] using hh
  · have hh := hv h
    simpa [characterTwist_apply, hχ h] using hh

/-- If a finite subgroup has nonzero order in `k`, vanishing of its fixed
vectors also implies vanishing of its fixed vectors in the contragredient. -/
theorem jacquet_dual_trivial_eq_bot_of_card_ne_zero
    (ρ : Representation k G V) (H : Subgroup G) [Finite H]
    (hcard : (Nat.card H : k) ≠ 0) (hρ : jacquet ρ H 1 = ⊥) :
    jacquet ρ.dual H 1 = ⊥ := by
  have htop : jacquet (ρ.comp H.subtype) (⊤ : Subgroup H) 1 = ⊥ := by
    apply le_antisymm
    · intro v hv
      have hv' : v ∈ jacquet ρ H 1 := by
        rw [mem_jacquet] at hv ⊢
        intro h
        exact hv ⟨h, trivial⟩
      rw [hρ] at hv'
      exact hv'
    · exact bot_le
  have htopCard : (Nat.card (⊤ : Subgroup H) : k) ≠ 0 := by
    rw [Nat.card_congr (Subgroup.topEquiv : (⊤ : Subgroup H) ≃* H).toEquiv]
    exact hcard
  apply le_antisymm
  · intro φ hφ
    have hφ' : φ ∈ characterSpace (ρ.dual.comp H.subtype) (1 : Character k H)⁻¹ := by
      have hi : (1 : Character k H)⁻¹ = 1 := by ext h; simp
      rw [hi]
      apply (mem_characterSpace _ _ _).mpr
      intro h
      have hh := (mem_jacquet ρ.dual H 1 φ).mp hφ h
      simpa using hh
    let e := characterFunctionalDualEquiv ρ H 1
    let A := e.symm ⟨φ, hφ'⟩
    have hA : A = 0 := intertwiner_eq_zero_of_trivial_target_of_card_ne_zero
      (ρ.comp H.subtype) (characterRepresentation (1 : Character k H)) ⊤ htopCard htop
      (by intro h; ext; simp) A
    have hφ0 : (⟨φ, hφ'⟩ : characterSpace (ρ.dual.comp H.subtype)
        (1 : Character k H)⁻¹) = 0 := by
      apply e.symm.injective
      simpa [A] using hA
    exact congrArg Subtype.val hφ0
  · exact bot_le

end FiniteGeneralLinear
