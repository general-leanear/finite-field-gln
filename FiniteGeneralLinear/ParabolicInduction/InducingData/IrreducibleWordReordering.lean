module

public import FiniteGeneralLinear.ParabolicInduction.InducingData.IrreducibleWordData

/-! # Reordering the actual irreducible inducing factors

The source's induction-in-stages and two-factor commutativity preserve
the character of a product after an adjacent interchange. Positive
ordered words provide the intermediate actual parabolic products,
including the empty tails at the ends of an interchange.

## References

- Carmon2023, §5.1, branching tables (5.1)–(5.2), and Lemmas 5.2–5.4
(cuspidal Speh and Steinberg
  induction).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.IrreducibleInducingData

variable {F K : Type*} [Field F] [Finite F] [Field K] [CharZero K] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem character_eq_of_cons_words {n : ℕ} (D E : IrreducibleInducingData F K n)
    (x : GeneralLinearIrreducible F K) (l m : List (GeneralLinearIrreducible F K))
    (hD : D.word = x :: l) (hE : E.word = x :: m)
    (ih : ∀ (r : ℕ) (T U : IrreducibleInducingData F K r), T.word = l → U.word = m →
      T.inducedRep.ρ.character = U.inducedRep.ρ.character) :
    D.inducedRep.ρ.character = E.inducedRep.ρ.character := by
  have hpD := D.word_positive
  rw [hD] at hpD
  have hpE := E.word_positive
  rw [hE] at hpE
  have hx : 0 < x.1 := hpD x (by simp)
  have hpl : ∀ χ ∈ l, 0 < χ.1 := fun χ hχ => hpD χ (List.mem_cons_of_mem _ hχ)
  have hpm : ∀ χ ∈ m, 0 < χ.1 := fun χ hχ => hpE χ (List.mem_cons_of_mem _ hχ)
  let r := (l.map Sigma.fst).sum
  have hn : x.1 + r = n := by
    have hh := D.word_degree_sum
    rw [hD] at hh
    exact hh
  have hdegm : (m.map Sigma.fst).sum = r := by
    have hh := E.word_degree_sum
    rw [hE] at hh
    change x.1 + (m.map Sigma.fst).sum = n at hh
    omega
  by_cases hr : r = 0
  · have hl : l = [] := word_nil_of_degree_zero l hpl hr
    have hm : m = [] := word_nil_of_degree_zero m hpm (hdegm.trans hr)
    exact inducedRep_character_eq_of_word_eq D E (by rw [hD, hE, hl, hm])
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    let T := ofWord l hpl r rfl
    let U := ofWord m hpm r hdegm
    let A := single hx x.2
    have ht := ih r T U (ofWord_word l hpl r rfl) (ofWord_word m hpm r hdegm)
    have hwD : D.word = A.word ++ T.word := by
      simpa only [A, T, single_word, ofWord_word, List.singleton_append] using hD
    have hwE : E.word = A.word ++ U.word := by
      simpa only [A, U, single_word, ofWord_word, List.singleton_append] using hE
    exact (character_eq_pair_of_word_eq hx hrpos D A T hn hwD).trans
      ((degreeEquiv_character_congr hn _ _ (pair_character_congr hx hrpos A A T U rfl ht)).trans
        (character_eq_pair_of_word_eq hx hrpos E A U hn hwE).symm)

theorem character_eq_of_swap_words {n : ℕ} (D E : IrreducibleInducingData F K n)
    (x y : GeneralLinearIrreducible F K) (l : List (GeneralLinearIrreducible F K))
    (hD : D.word = x :: y :: l) (hE : E.word = y :: x :: l) :
    D.inducedRep.ρ.character = E.inducedRep.ρ.character := by
  have hpD := D.word_positive
  rw [hD] at hpD
  have hx : 0 < x.1 := hpD x (by simp)
  have hy : 0 < y.1 := hpD y (by simp)
  have hpl : ∀ χ ∈ l, 0 < χ.1 := fun χ hχ => hpD χ (by simp only [List.mem_cons]; tauto)
  let A := single hx x.2
  let B := single hy y.2
  let P := pair hx hy A B
  let Q := degreeEquiv (Nat.add_comm y.1 x.1) (pair hy hx B A)
  have hP : P.word = [x, y] := by
    simp only [P, A, B, pair_word, single_word, List.singleton_append]
  have hQ : Q.word = [y, x] := by
    simp only [Q, B, A, degreeEquiv_word, pair_word, single_word, List.singleton_append]
  have hPQ : P.inducedRep.ρ.character = Q.inducedRep.ρ.character :=
    pair_comm_character hx hy A B
  let r := (l.map Sigma.fst).sum
  have hn : (x.1 + y.1) + r = n := by
    have hh := D.word_degree_sum
    rw [hD] at hh
    change x.1 + (y.1 + r) = n at hh
    omega
  by_cases hr : r = 0
  · have hl : l = [] := word_nil_of_degree_zero l hpl hr
    have hn' : x.1 + y.1 = n := by omega
    have hd : D.inducedRep.ρ.character = (degreeEquiv hn' P).inducedRep.ρ.character := by
      apply inducedRep_character_eq_of_word_eq
      rw [degreeEquiv_word, hP, hD, hl]
    have he : E.inducedRep.ρ.character = (degreeEquiv hn' Q).inducedRep.ρ.character := by
      apply inducedRep_character_eq_of_word_eq
      rw [degreeEquiv_word, hQ, hE, hl]
    exact hd.trans ((degreeEquiv_character_congr hn' P Q hPQ).trans he.symm)
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    have hxy : 0 < x.1 + y.1 := by omega
    let T := ofWord l hpl r rfl
    have hwD : D.word = P.word ++ T.word := by
      rw [hD, hP, ofWord_word]
      rfl
    have hwE : E.word = Q.word ++ T.word := by
      rw [hE, hQ, ofWord_word]
      rfl
    exact (character_eq_pair_of_word_eq hxy hrpos D P T hn hwD).trans
      ((degreeEquiv_character_congr hn _ _ (pair_character_congr hxy hrpos P Q T T hPQ rfl)).trans
        (character_eq_pair_of_word_eq hxy hrpos E Q T hn hwE).symm)

end FiniteGeneralLinear.IrreducibleInducingData
