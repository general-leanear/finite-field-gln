module

public import FiniteGeneralLinear.FiniteGroup.Characters.CharacterDecomposition

/-!
# Multiplicity formulas for semisimple representations

The dimension of an intertwining space is the sum, over irreducible characters,
of the products of their multiplicities. This is the semisimple step in the
tabular multiplicity formula.

## References

- Related multiplicity formulas: Carmon2023, §2.1, Theorem 2.5;
Theorem 3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped BigOperators

variable {k G V W : Type*} [Field k] [Group G] [Finite G] [CharZero k] [IsAlgClosed k]
  [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Module.Finite k W]

/-- The multiplicity of an irreducible character in a representation. -/
def multiplicity {M : Type*} [AddCommMonoid M] [Module k M]
    (χ : IrreducibleCharacter k G) (ρ : Representation k G M) : ℕ :=
  Module.finrank k (χ.representation.IntertwiningMap ρ)

/-- The semisimple multiplicity formula for an intertwining space. -/
theorem finrank_intertwining_eq_sum_multiplicities
    (ρ : Representation k G V) (σ : Representation k G W) :
    Module.finrank k (ρ.IntertwiningMap σ) =
      ∑ χ : IrreducibleCharacter k G, multiplicity χ ρ * multiplicity χ σ := by
  classical
  let := Fintype.ofFinite G
  let : Invertible (Nat.card G : k) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  apply Nat.cast_injective (R := k)
  calc
    (Module.finrank k (ρ.IntertwiningMap σ) : k) =
        (Nat.card G : k)⁻¹ * ∑ g, σ.character g *
          (∑ χ : IrreducibleCharacter k G, (multiplicity χ ρ : k) * χ.val g⁻¹) := by
      rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
      congr 1
      apply Finset.sum_congr rfl
      intro g _
      congr 1
      have h := congrFun (character_eq_sum_irreducibles ρ) g⁻¹
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, multiplicity] using h
    _ = ∑ χ : IrreducibleCharacter k G,
        (multiplicity χ ρ : k) * ((Nat.card G : k)⁻¹ * ∑ g, σ.character g * χ.val g⁻¹) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro χ _
      apply Finset.sum_congr rfl
      intro g _
      ring
    _ = ∑ χ : IrreducibleCharacter k G, (multiplicity χ ρ : k) * (multiplicity χ σ : k) := by
      apply Finset.sum_congr rfl
      intro χ _
      congr 1
      exact coefficient_eq_finrank χ σ
    _ = (∑ χ : IrreducibleCharacter k G, multiplicity χ ρ * multiplicity χ σ : ℕ) := by
      simp only [Nat.cast_sum, Nat.cast_mul]

/-- Intertwining dimensions are symmetric for semisimple finite-group representations. -/
theorem finrank_intertwining_comm (ρ : Representation k G V) (σ : Representation k G W) :
    Module.finrank k (ρ.IntertwiningMap σ) = Module.finrank k (σ.IntertwiningMap ρ) := by
  rw [finrank_intertwining_eq_sum_multiplicities, finrank_intertwining_eq_sum_multiplicities]
  apply Finset.sum_congr rfl
  intro χ _
  exact Nat.mul_comm _ _

/-- The squared norm of a representation is the sum of the squares of its multiplicities. -/
theorem finrank_end_eq_sum_sq_multiplicities (ρ : Representation k G V) :
    Module.finrank k (ρ.IntertwiningMap ρ) =
      ∑ χ : IrreducibleCharacter k G, (multiplicity χ ρ) ^ 2 := by
  simpa only [pow_two] using finrank_intertwining_eq_sum_multiplicities ρ ρ

/-- Two representations have orthogonal characters exactly when they share no irreducible. -/
theorem finrank_intertwining_eq_zero_iff (ρ : Representation k G V) (σ : Representation k G W) :
    Module.finrank k (ρ.IntertwiningMap σ) = 0 ↔
      ∀ χ : IrreducibleCharacter k G, multiplicity χ ρ = 0 ∨ multiplicity χ σ = 0 := by
  rw [finrank_intertwining_eq_sum_multiplicities]
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),
    Finset.mem_univ, forall_const, Nat.mul_eq_zero]

end FiniteGeneralLinear
