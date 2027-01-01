module

public import FiniteGeneralLinear.FiniteGroup.TensorProducts.InductionTensorFamily
public import Mathlib.Tactic

/-!
# Equivalence detected by the norm of a character difference
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V W : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [Finite G]
  [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Module.Finite k W]

/-- A character difference with zero squared norm is zero.

Reference: Related character norm and orthogonality: Carmon2023,
§2.1, character-space
preliminaries; Math738Lectures, Chapter 2, “Harmonic analysis for finite groups.”
-/
theorem representation_equiv_of_norm_difference_zero
    (ρ : Representation k G V) (σ : Representation k G W)
    (h : Module.finrank k (ρ.IntertwiningMap ρ) + Module.finrank k (σ.IntertwiningMap σ) =
      2 * Module.finrank k (ρ.IntertwiningMap σ)) : Nonempty (ρ.Equiv σ) := by
  classical
  apply representation_equiv_of_multiplicities_eq
  rw [finrank_end_eq_sum_sq_multiplicities, finrank_end_eq_sum_sq_multiplicities,
    finrank_intertwining_eq_sum_multiplicities] at h
  have hz : (∑ χ : IrreducibleCharacter k G,
      ((multiplicity χ ρ : ℤ) - multiplicity χ σ) ^ 2) = 0 := by
    have hc : (∑ χ : IrreducibleCharacter k G, (multiplicity χ ρ : ℤ) ^ 2) +
        (∑ χ : IrreducibleCharacter k G, (multiplicity χ σ : ℤ) ^ 2) =
        2 * ∑ χ : IrreducibleCharacter k G, (multiplicity χ ρ : ℤ) * multiplicity χ σ := by
      exact_mod_cast h
    simp_rw [sub_sq, mul_assoc]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  intro χ
  have hc := (Finset.sum_eq_zero_iff_of_nonneg (fun χ _ => sq_nonneg
    ((multiplicity χ ρ : ℤ) - multiplicity χ σ))).mp hz χ (Finset.mem_univ χ)
  have he : (multiplicity χ ρ : ℤ) = multiplicity χ σ := by nlinarith
  exact_mod_cast he

end FiniteGeneralLinear
