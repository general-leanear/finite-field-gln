module

public import FiniteGeneralLinear.FiniteGroup.Representations.InvariantBilinear
public import FiniteGeneralLinear.FiniteGroup.Duality.DualFunctors

/-! # Duality preserves the dimension of invariant bilinear forms

## References

- Related invariant-form duality: Carmon2023, §2.1, Definition 2.1
(character-isotypic Jacquet
  space) and Theorem 2.5 (Frobenius reciprocity); Theorem 3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V W : Type*} [Field k] [CharZero k] [Group G] [Finite G]
  [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Module.Finite k W]

/-- Simultaneous duality preserves the dimension of invariant bilinear forms. -/
theorem finrank_invariantBilinearForms_dual (ρ : Representation k G V)
    (σ : Representation k G W) :
    Module.finrank k (invariantBilinearForms ρ.dual σ.dual) =
      Module.finrank k (invariantBilinearForms ρ σ) := by
  let := Fintype.ofFinite G
  let : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [(invariantBilinearDualEquiv ρ.dual σ.dual).finrank_eq,
    (invariantBilinearDualEquiv ρ σ).finrank_eq]
  apply Nat.cast_injective (R := k)
  rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank,
    ← Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
  simp only [Representation.char_dual, inv_inv]
  apply congrArg (fun z : k => (Nat.card G : k)⁻¹ * z)
  exact (Equiv.sum_comp (Equiv.inv G) (fun g => σ.character g * ρ.character g)).symm

end FiniteGeneralLinear
