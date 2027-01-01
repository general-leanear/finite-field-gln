module

public import FiniteGeneralLinear.ParabolicInduction.InducingData.IrreducibleDataLaws
public import FiniteGeneralLinear.FiniteGroup.Induction.InducedTensorCharacterCongruence

/-! # Actual inducing data for a positive ordered word

An ordered list of positive-degree irreducible classes specifies an
actual coordinate parabolic and its irreducible factors. This provides
the intermediate products when induction in stages and two-factor
commutativity reorder a parabolic product.

## References

- Carmon2023, §5.1, branching tables (5.1)–(5.2), and Lemmas 5.2–5.4
(cuspidal Speh and Steinberg
  induction).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.IrreducibleInducingData

variable {F K : Type*} [Field F] [Field K] {n : ℕ}

/-- Construct consecutive irreducible inducing data from a word of positive-degree characters with
prescribed degree sum. -/
def ofWord (l : List (GeneralLinearIrreducible F K))
    (hpos : ∀ χ ∈ l, 0 < χ.1) (n : ℕ) (hsum : (l.map Sigma.fst).sum = n) :
    IrreducibleInducingData F K n where
  blocks := {
    length := l.length
    size i := (l.get i).1
    coordinates := Fintype.equivFinOfCardEq (by
      simp only [Fintype.card_sigma, Fintype.card_fin]
      rw [← List.sum_ofFn]
      change (List.ofFn (Sigma.fst ∘ l.get)).sum = n
      rw [← List.map_ofFn, List.ofFn_get]
      exact hsum) }
  positive i := hpos (l.get i) (List.get_mem _ _)
  characters i := (l.get i).2

@[simp] theorem ofWord_word (l : List (GeneralLinearIrreducible F K))
    (hpos : ∀ χ ∈ l, 0 < χ.1) (n : ℕ) (hsum : (l.map Sigma.fst).sum = n) :
    (ofWord l hpos n hsum).word = l := by
  change List.ofFn (fun i => (⟨(l.get i).1, (l.get i).2⟩ : GeneralLinearIrreducible F K)) = l
  simpa only [Sigma.eta] using List.ofFn_get l

theorem word_positive (D : IrreducibleInducingData F K n) : ∀ χ ∈ D.word, 0 < χ.1 := by
  intro χ hχ
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hχ
  exact D.positive i

theorem word_nil_of_degree_zero (l : List (GeneralLinearIrreducible F K))
    (hpos : ∀ χ ∈ l, 0 < χ.1) (hsum : (l.map Sigma.fst).sum = 0) : l = [] := by
  cases l with
  | nil => rfl
  | cons χ l =>
    have hp : 0 < χ.1 := hpos χ (by simp)
    simp only [List.map_cons, List.sum_cons] at hsum
    omega

variable [Finite F] [CharZero K] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem pair_character_congr {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (D D' : IrreducibleInducingData F K a) (E E' : IrreducibleInducingData F K b)
    (hD : D.inducedRep.ρ.character = D'.inducedRep.ρ.character)
    (hE : E.inducedRep.ρ.character = E'.inducedRep.ρ.character) :
    (pair ha hb D E).inducedRep.ρ.character =
      (pair ha hb D' E').inducedRep.ρ.character := by
  let B := pairBlocks ha hb
  let P := pairFactors ha hb D E
  let Q := pairFactors ha hb D' E'
  have he (i : Fin 2) : (P i).inducedRep.ρ.character = (Q i).inducedRep.ρ.character := by
    fin_cases i
    · exact hD
    · exact hE
  have hc := inducedTensorFamily_character_congr B.parabolic B.projection
    (fun i => (P i).inducedRep.ρ) (fun i => (Q i).inducedRep.ρ) he
  exact (refinement_bundled_character B P).symm.trans
    (hc.trans (refinement_bundled_character B Q))

omit [Finite F] [CharZero K] [IsAlgClosed K] in
theorem character_eq_pair_of_word_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (D : IrreducibleInducingData F K n) (A : IrreducibleInducingData F K a)
    (B : IrreducibleInducingData F K b) (hn : a + b = n)
    (hw : D.word = A.word ++ B.word) :
    D.inducedRep.ρ.character = (degreeEquiv hn (pair ha hb A B)).inducedRep.ρ.character := by
  apply inducedRep_character_eq_of_word_eq
  rw [degreeEquiv_word, pair_word]
  exact hw

end FiniteGeneralLinear.IrreducibleInducingData
