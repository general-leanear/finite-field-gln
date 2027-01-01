module

public import FiniteGeneralLinear.ParabolicInduction.Branching.CuspidalBranchingStep
public import FiniteGeneralLinear.ParabolicInduction.InducingData.IrreducibleDataComparison
public import FiniteGeneralLinear.ParabolicInduction.Products.Duality

/-! # Contragredient multiplicities in the extremal branching step

The actual two-factor induction in Carmon's Section 5.1 commutes
with
contragredience. Thus every zero-or-one multiplicity distinguishing the
new constituent from the common constituent is preserved by duality.

## References

- Carmon2023, §5.1, branching tables (5.1)–(5.2), and Lemmas 5.2–5.4
(cuspidal Speh and Steinberg
  induction).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.CuspidalBranching

variable {F : Type*} [Field F] [Finite F] {a b : ℕ} (ha : 0 < a) (hb : 0 < b)

/-- The two-block irreducible inducing data obtained by adjoining the terminal cuspidal factor. -/
def successorData (ξ : IrreducibleCharacter ℂ (GeneralLinear a F))
    (ρ : IrreducibleCharacter ℂ (GeneralLinear b F)) :
    IrreducibleInducingData F ℂ (a + b) where
  blocks := BlockDecomposition.ofComposition (composition ha hb)
  positive i := (composition ha hb).one_le_blocksFun i
  characters := factorFamily ha hb ξ ρ

theorem successorInduction_dual_character
    (ξ : IrreducibleCharacter ℂ (GeneralLinear a F))
    (ρ : IrreducibleCharacter ℂ (GeneralLinear b F)) :
    Representation.character (V := Module.Dual ℂ (SuccessorSpace ha hb ξ ρ))
      (successorInduction ha hb ξ ρ).dual =
      Representation.character (V := SuccessorSpace ha hb ξ.dual ρ.dual)
        (successorInduction ha hb ξ.dual ρ.dual) := by
  let D := successorData ha hb ξ ρ
  let E := successorData ha hb ξ.dual ρ.dual
  have hw : D.dual.word = E.word := by
    change List.ofFn (fun i : Fin 2 =>
      (⟨(composition ha hb).blocksFun i, (factorFamily ha hb ξ ρ i).dual⟩ :
        GeneralLinearIrreducible F ℂ)) =
      List.ofFn (fun i : Fin 2 =>
        (⟨(composition ha hb).blocksFun i, factorFamily ha hb ξ.dual ρ.dual i⟩ :
          GeneralLinearIrreducible F ℂ))
    apply congrArg List.ofFn
    funext i
    fin_cases i <;> rfl
  exact (Representation.char_iso D.dualInductionEquiv).trans
    (IrreducibleInducingData.inducedRep_character_eq_of_word_eq D.dual E hw)

theorem successorInduction_dual_multiplicity
    (ξ : IrreducibleCharacter ℂ (GeneralLinear a F))
    (ρ : IrreducibleCharacter ℂ (GeneralLinear b F))
    (η : IrreducibleCharacter ℂ (GeneralLinear (a + b) F)) :
    multiplicity η.dual (successorInduction ha hb ξ.dual ρ.dual) =
      multiplicity η (successorInduction ha hb ξ ρ) := by
  unfold multiplicity
  rw [finrank_intertwining_character_congr_right
    (U := Fin η.dual.dimension → ℂ) (V := SuccessorSpace ha hb ξ.dual ρ.dual)
    (W := Module.Dual ℂ (SuccessorSpace ha hb ξ ρ))
    η.dual.representation (successorInduction ha hb ξ.dual ρ.dual)
    (successorInduction ha hb ξ ρ).dual
    (successorInduction_dual_character ha hb ξ ρ).symm]
  exact multiplicity_dual (V := SuccessorSpace ha hb ξ ρ) η (successorInduction ha hb ξ ρ)

end FiniteGeneralLinear.CuspidalBranching
