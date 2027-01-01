module

public import FiniteGeneralLinear.FiniteGroup.TensorProducts.ExternalTensor
public import FiniteGeneralLinear.FiniteGroup.Characters.CharacterEquivalence

/-! # Expanding one inducing tensor factor into its constituents

This is the semisimple decomposition used when peeling off a last
cuspidal factor in Carmon's Lemma 5.3. The formula applies to the
actual
external tensor product of finite-group representations.

## References

- Carmon2023, Lemma 5.3.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G H U V W : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [Group G] [Finite G] [Group H] [Finite H]
  [AddCommGroup U] [Module k U] [Module.Finite k U]
  [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Module.Finite k W]

/-- The intertwining dimension into an external tensor product expands over the irreducible
constituents of its first factor. -/
theorem finrank_hom_externalTensor_eq_sum_left
    (π : Representation k (G × H) U) (σ : Representation k G V)
    (τ : Representation k H W) :
    Module.finrank k (π.IntertwiningMap (externalTensor σ τ)) =
      ∑ χ : IrreducibleCharacter k G, multiplicity χ σ *
        Module.finrank k (π.IntertwiningMap (externalTensor χ.representation τ)) := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite H
  let : Invertible (Nat.card (G × H) : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  apply Nat.cast_injective (R := k)
  rw [Nat.cast_sum]
  simp only [Nat.cast_mul, ← Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
  simp only [Fintype.sum_prod_type, externalTensor_character,
    IrreducibleCharacter.representation_character]
  have hσ (g : G) : σ.character g =
      ∑ χ : IrreducibleCharacter k G, (multiplicity χ σ : k) * χ.val g := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, multiplicity] using
      congrFun (character_eq_sum_irreducibles σ) g
  simp only [hσ, Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext g
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro χ _
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro h _
  ring

end FiniteGeneralLinear
