module

public import FiniteGeneralLinear.Whittaker.Characters.RankOneCharacter
public import FiniteGeneralLinear.ParabolicInduction.Support.CuspidalSupportDuality

/-! # The cuspidal support of the dual of a `GL₁` representation

## References

- Related rank-one contragredient Whittaker model: Carmon2023, §4.2;
Math738Lectures, Chapter 6,
  §“Whittaker model of contragredient.”
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F : Type*} [Field F] [Finite F]

omit [Finite F] in
theorem rankOne_dual_class (τ : IrreducibleCharacter ℂ (GeneralLinear 1 F)) :
    (⟨1, τ.dual⟩ : GeneralLinearIrreducible F ℂ) =
      rankOneCharacterClass (centralCharacter τ.representation)⁻¹ := by
  apply congrArg (Sigma.mk 1)
  apply Subtype.ext
  funext g
  change τ.dual.val g =
    (rankOneCharacterClass (centralCharacter τ.representation)⁻¹).2.val g
  rw [IrreducibleCharacter.dual_val, rankOne_character,
    rankOneCharacterClass_character]
  simp only [map_inv, MonoidHom.inv_apply]

theorem cuspidalSupport_rankOne_dual (τ : IrreducibleCharacter ℂ (GeneralLinear 1 F)) :
    cuspidalSupport τ.dual.representation =
      {rankOneCharacterClass (centralCharacter τ.representation)⁻¹} := by
  rw [cuspidalSupport_of_isCuspidal _ (by decide) (isCuspidal_degree_one _),
    generalLinearIrreducibleClass_representation, rankOne_dual_class]

end FiniteGeneralLinear.Whittaker
