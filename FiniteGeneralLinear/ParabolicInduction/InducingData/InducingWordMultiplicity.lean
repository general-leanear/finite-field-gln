module

public import FiniteGeneralLinear.ParabolicInduction.InducingData.IrreducibleDataComparison

/-! # Multiplicity depends on the irreducible class and the inducing word

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.IrreducibleInducingData

variable {F K : Type*} [Field F] [Finite F] [Field K] [CharZero K]
  {m n : ℕ}

/-- Equal degree-labelled irreducibles and equal inducing words give the same induction
multiplicity. -/
theorem multiplicity_eq_of_class_word_eq
    (χ : IrreducibleCharacter K (GeneralLinear m F))
    (η : IrreducibleCharacter K (GeneralLinear n F))
    (D : IrreducibleInducingData F K m) (E : IrreducibleInducingData F K n)
    (hc : (⟨m, χ⟩ : GeneralLinearIrreducible F K) = ⟨n, η⟩)
    (hw : D.word = E.word) :
    multiplicity χ D.inducedRep.ρ = multiplicity η E.inducedRep.ρ := by
  have hn : m = n := congrArg Sigma.fst hc
  subst n
  have he : χ = η := eq_of_heq (Sigma.mk.inj hc).2
  subst η
  exact finrank_intertwining_character_congr_right _ _ _
    (inducedRep_character_eq_of_word_eq D E hw)

end FiniteGeneralLinear.IrreducibleInducingData
