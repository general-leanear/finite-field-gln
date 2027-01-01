module

public import FiniteGeneralLinear.FiniteGroup.Bessel.CharacterBessel
public import FiniteGeneralLinear.FiniteGroup.Jacquet.Jacquet

/-! # Dimensions of character Jacquet spaces under contragredience -/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V : Type*} [Field k] [CharZero k] [Group G]
  [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- Duality preserves character multiplicities, while inverting the character.

Reference: Related duality for Jacquet spaces: Carmon2023, §2.1,
Theorem 2.5, and Theorem 3.15.
-/
theorem finrank_jacquet_dual (ρ : Representation k G V) (H : Subgroup G) [Finite H]
    (χ : Character k H) :
    Module.finrank k (jacquet ρ.dual H χ⁻¹) = Module.finrank k (jacquet ρ H χ) := by
  let := Fintype.ofFinite H
  have he (τ : Representation k G V) (η : Character k H) :
      jacquet τ H η = characterSpace (τ.comp H.subtype) η := by
    ext v
    simp only [mem_jacquet, mem_characterSpace]
    rfl
  have hd : jacquet ρ.dual H χ⁻¹ = characterSpace (ρ.dual.comp H.subtype) χ⁻¹ := by
    ext v
    simp only [mem_jacquet, mem_characterSpace]
    rfl
  rw [he, hd]
  apply Nat.cast_injective (R := k)
  change (Module.finrank k (characterSpace (ρ.dual.comp H.subtype) χ⁻¹) : k) =
    (Module.finrank k (characterSpace (ρ.comp H.subtype) χ) : k)
  rw [← besselCoefficient_one, ← besselCoefficient_one, besselCoefficient_dual, inv_one]

end FiniteGeneralLinear
