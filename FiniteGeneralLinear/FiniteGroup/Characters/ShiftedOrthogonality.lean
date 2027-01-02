module

public import FiniteGeneralLinear.FiniteGroup.Characters.ClassSum

/-! # Schur orthogonality with a translated character -/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V W : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [Group G] [Fintype G]
  [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Module.Finite k W]

omit [Module.Finite k W] in
open Classical in
/-- Translating one character in Schur orthogonality gives its value divided by its degree.

Reference: Related Bessel orthogonality: Roditty2010, Chapter 6, §6.1, pp. 38–41; Math738Lectures,
Proposition 7.22.
-/
theorem shifted_character_orthogonality
    (ρ : Representation k G V) (σ : Representation k G W)
    [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ] (g : G) :
    (Nat.card G : k)⁻¹ * ∑ x : G, ρ.character (g * x) * σ.character x⁻¹ =
      (if Nonempty (ρ.Equiv σ) then (Module.finrank k V : k)⁻¹ else 0) * ρ.character g := by
  let : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hf : ∀ x h : G, σ.character (h * x * h⁻¹)⁻¹ = σ.character x⁻¹ := by
    intro x h
    simp only [mul_inv_rev, inv_inv]
    rw [← mul_assoc, Representation.char_conj]
  have ht := congrArg
    (fun A : ρ.IntertwiningMap ρ => LinearMap.trace k V (ρ g * A.toLinearMap))
    (classSum_eq_scalar ρ (fun x => σ.character x⁻¹) hf)
  have hi : Nonempty (σ.Equiv ρ) ↔ Nonempty (ρ.Equiv σ) :=
    ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩
  have he : (Nat.card G : k)⁻¹ * classSumScalar ρ (fun x => σ.character x⁻¹) =
      if Nonempty (ρ.Equiv σ) then (Module.finrank k V : k)⁻¹ else 0 := by
    unfold classSumScalar
    calc
      _ = (Module.finrank k V : k)⁻¹ *
          ((Nat.card G : k)⁻¹ * ∑ x, ρ.character x * σ.character x⁻¹) := by
        simp only [mul_comm (σ.character _), mul_left_comm]
      _ = _ := by rw [Representation.char_orthonormal, hi]; split <;> simp_all
  have hs : (∑ x : G, ρ.character (g * x) * σ.character x⁻¹) =
      classSumScalar ρ (fun x => σ.character x⁻¹) * ρ.character g := by
    change LinearMap.trace k V (ρ g * (∑ x, σ.character x⁻¹ • ρ x)) =
      LinearMap.trace k V (ρ g * (classSumScalar ρ (fun x => σ.character x⁻¹) • 1)) at ht
    simpa only [Finset.mul_sum, mul_smul_comm, mul_one, map_sum, map_smul,
      smul_eq_mul, ← map_mul, Representation.character, mul_comm] using ht
  rw [hs, ← mul_assoc, he]

end FiniteGeneralLinear
