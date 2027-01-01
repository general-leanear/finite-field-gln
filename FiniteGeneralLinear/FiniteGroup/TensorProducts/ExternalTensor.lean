module

public import FiniteGeneralLinear.FiniteGroup.Representations.SchurCriterion
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorProduct
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.ExternalTensorIrreducible
public import Mathlib.RepresentationTheory.Character

/-!
# External tensor products of finite-group representations

Intertwining dimensions multiply under external tensor products. In particular,
an external tensor product of irreducible representations is irreducible.

## References

- Carmon2023, §3.1, Propositions 3.2–3.4 (external tensor products
and parabolic induction);
  Theorem 3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped TensorProduct BigOperators

variable {k G H V W V' W' : Type*} [Field k] [Group G] [Group H]
  [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Module.Finite k W]
  [AddCommGroup V'] [Module k V'] [Module.Finite k V']
  [AddCommGroup W'] [Module k W'] [Module.Finite k W']

/-- The character of an external tensor product is the product of the characters. -/
theorem externalTensor_character (ρ : Representation k G V) (τ : Representation k H W)
    (g : G) (h : H) :
    (externalTensor ρ τ).character (g, h) = ρ.character g * τ.character h := by
  rw [externalTensor, Representation.char_tensor]
  rfl

/-- Intertwining dimensions multiply for representations of a direct product. -/
theorem finrank_externalTensor_intertwining [Finite G] [Finite H] [CharZero k]
    (ρ : Representation k G V) (τ : Representation k H W)
    (σ : Representation k G V') (ω : Representation k H W') :
    Module.finrank k ((externalTensor ρ τ).IntertwiningMap (externalTensor σ ω)) =
      Module.finrank k (ρ.IntertwiningMap σ) * Module.finrank k (τ.IntertwiningMap ω) := by
  let := Fintype.ofFinite G
  let := Fintype.ofFinite H
  let : Invertible (Nat.card G : k) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let : Invertible (Nat.card H : k) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let : Invertible (Nat.card (G × H) : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  apply Nat.cast_injective (R := k)
  rw [Nat.cast_mul, ← Representation.card_inv_mul_sum_char_mul_char_eq_finrank,
    ← Representation.card_inv_mul_sum_char_mul_char_eq_finrank,
    ← Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
  simp only [Nat.card_prod, Nat.cast_mul, mul_inv_rev, Fintype.sum_prod_type,
    Prod.inv_mk, externalTensor_character]
  have he : (∑ g : G, ∑ h : H,
      (σ.character g * ω.character h) * (ρ.character g⁻¹ * τ.character h⁻¹)) =
      (∑ g : G, σ.character g * ρ.character g⁻¹) *
        (∑ h : H, ω.character h * τ.character h⁻¹) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro g _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    ring
  rw [he]
  ring

end FiniteGeneralLinear
