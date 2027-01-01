module

public import FiniteGeneralLinear.FiniteGroup.TensorProducts.InductionTensorFamily
public import Mathlib.Algebra.Group.Conj

/-!
# Comparing inductions by a bijection of conjugate elements

A bijection between two subgroups which preserves ambient conjugacy classes
and the inducing characters gives equivalent induced representations. The
bijection need not be a group homomorphism.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V W : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [Finite G]
  [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Module.Finite k W]

/-- Induction depends only on the subgroup's distribution of inducing character
values among ambient conjugacy classes. -/
def inducedEquivOfClassBijection (H K : Subgroup G)
    (π : Representation k H V) (τ : Representation k K W) (e : H ≃ K)
    (hc : ∀ h : H, IsConj (h : G) (e h : G))
    (hχ : ∀ h : H, π.character h = τ.character (e h)) :
    (induced H π).Equiv (induced K τ) := by
  classical
  apply Classical.choice
  apply representation_equiv_of_multiplicities_eq
  intro χ
  unfold multiplicity induced
  rw [(coindHomEquiv H.subtype χ.representation π).finrank_eq,
    (coindHomEquiv K.subtype χ.representation τ).finrank_eq]
  let := Fintype.ofFinite H
  let := Fintype.ofFinite K
  let : Invertible (Nat.card H : k) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let : Invertible (Nat.card K : k) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  apply Nat.cast_injective (R := k)
  rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank,
    ← Representation.card_inv_mul_sum_char_mul_char_eq_finrank,
    Nat.card_congr e, ← Equiv.sum_comp e]
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  rw [hχ h]
  congr 1
  change χ.representation.character ((h : G)⁻¹) =
    χ.representation.character ((e h : G)⁻¹)
  obtain ⟨g, hg⟩ := isConj_iff.mp (hc h)
  rw [← hg]
  simpa only [mul_inv_rev, inv_inv, mul_assoc] using
    (Representation.char_conj χ.representation (h : G)⁻¹ g).symm

end FiniteGeneralLinear
