module

public import FiniteGeneralLinear.Whittaker.Models.Bessel
public import FiniteGeneralLinear.ParabolicInduction.Support.RankOneCharacters

/-! # Identifying a `GL₁` irreducible with its field character

## References

- Related rank-one Whittaker character: Roditty2010, §2.4, pp. 9–12; Math738Lectures, Chapter 6,
  Whittaker-model construction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F : Type*} [Field F] [Finite F]

omit [Finite F] in
theorem scalar_det_degree_one (g : GeneralLinear 1 F) :
    Matrix.GeneralLinearGroup.scalar (Fin 1) (Matrix.GeneralLinearGroup.det g) = g := by
  apply Units.ext
  ext i j
  fin_cases i
  fin_cases j
  change (Matrix.scalar (Fin 1) (Matrix.GeneralLinearGroup.det g : F)) 0 0 = g.val 0 0
  simp [Matrix.GeneralLinearGroup.val_det_apply]

omit [Finite F] in
theorem rankOne_character (τ : IrreducibleCharacter ℂ (GeneralLinear 1 F))
    (g : GeneralLinear 1 F) :
    τ.val g = (centralCharacter τ.representation (Matrix.GeneralLinearGroup.det g) : ℂ) := by
  let : IsMulCommutative (GeneralLinear 1 F) := IsMulCommutative.of_comm (by
    intro x y
    apply Units.ext
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, mul_comm])
  have hd := Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative τ.representation
  have he := centralCharacterAlong_action τ.representation
    (Matrix.GeneralLinearGroup.scalar (Fin 1)) Matrix.GeneralLinearGroup.scalar_commute
      (Matrix.GeneralLinearGroup.det g)
  rw [scalar_det_degree_one] at he
  rw [← IrreducibleCharacter.representation_character]
  change LinearMap.trace ℂ _ (τ.representation g) = _
  rw [he, map_smul, LinearMap.trace_one, hd]
  simp [centralCharacter]

omit [Finite F] in
theorem rankOne_class (τ : IrreducibleCharacter ℂ (GeneralLinear 1 F)) :
    (⟨1, τ⟩ : GeneralLinearIrreducible F ℂ) =
      rankOneCharacterClass (centralCharacter τ.representation) := by
  apply congrArg (Sigma.mk 1)
  apply Subtype.ext
  funext g
  change τ.val g =
    (rankOneCharacterClass (centralCharacter τ.representation)).2.val g
  rw [rankOneCharacterClass_character, rankOne_character]

end FiniteGeneralLinear.Whittaker
