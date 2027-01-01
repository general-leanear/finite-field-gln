module

public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterSpaces
public import FiniteGeneralLinear.FiniteGroup.TensorFamilies.TensorFamilyCharacters
public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.TwistFunctors

/-! # Character eigenspaces of external tensor products

## References

- Math738Lectures, Theorem 6.10 and Corollary 6.12.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V : Type*} [Field k] [CharZero k] [Group G] [Fintype G]
  [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- Character averaging computes the dimension of a character eigenspace. -/
theorem finrank_characterSpace_eq_sum (ρ : Representation k G V) (χ : Character k G) :
    (Module.finrank k (characterSpace ρ χ) : k) =
      (Nat.card G : k)⁻¹ * ∑ g, (χ g : k)⁻¹ * ρ.character g := by
  let : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [← (characterSpaceHomEquiv ρ χ).finrank_eq,
    ← Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
  simp only [characterRepresentation_character, map_inv, Units.val_inv_eq_inv_val, mul_comm]

variable {I : Type*} [Fintype I] {H W : I → Type*}
  [∀ i, Group (H i)] [∀ i, Finite (H i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] [∀ i, Module.Finite k (W i)]

/-- Character multiplicities multiply across any finite family of independent factors. -/
theorem finrank_characterSpace_tensorFamily (ρ : ∀ i, Representation k (H i) (W i))
    (χ : ∀ i, Character k (H i)) :
    Module.finrank k (characterSpace (externalTensorFamily ρ) (piCharacter χ)) =
      ∏ i, Module.finrank k (characterSpace (ρ i) (χ i)) := by
  classical
  let := fun i => Fintype.ofFinite (H i)
  apply Nat.cast_injective (R := k)
  rw [Nat.cast_prod, finrank_characterSpace_eq_sum]
  simp only [externalTensorFamily_character, piCharacter, MonoidHom.coe_mk, OneHom.coe_mk,
    Units.coe_prod, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (g : H i) => (χ i g : k)⁻¹ * (ρ i).character g)]
  have hc : (Nat.card (∀ i, H i) : k) = ∏ i, (Nat.card (H i) : k) := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_pi, Nat.cast_prod]
  rw [hc, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact (finrank_characterSpace_eq_sum (ρ i) (χ i)).symm

end FiniteGeneralLinear
