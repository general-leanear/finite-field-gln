module

public import FiniteGeneralLinear.ParabolicInduction.InducingData.IrreducibleWordReordering

/-! # A parabolic product depends only on its irreducible factor multiset

Induct on a permutation of the ordered word. A common head is preserved
by induction in stages; adjacent factors interchange by the actual
two-factor commutativity theorem. All intermediate words are realized
by coordinate parabolics over the finite field.

## References

- Carmon2023, §5.1, branching tables (5.1)–(5.2), and Lemmas 5.2–5.4
(cuspidal Speh and Steinberg
  induction).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.IrreducibleInducingData

variable {F K : Type*} [Field F] [Finite F] [Field K] [CharZero K] [IsAlgClosed K]

/-- Permuting an ordered family of irreducible inducing factors preserves the induced character. -/
theorem inducedRep_character_eq_of_word_perm {n : ℕ} (D E : IrreducibleInducingData F K n)
    (hp : D.word.Perm E.word) : D.inducedRep.ρ.character = E.inducedRep.ρ.character := by
  have H : ∀ (l m : List (GeneralLinearIrreducible F K)), l.Perm m →
      ∀ (n : ℕ) (D E : IrreducibleInducingData F K n), D.word = l → E.word = m →
        D.inducedRep.ρ.character = E.inducedRep.ρ.character := by
    intro l m hp
    induction hp with
    | nil =>
      intro n D E hD hE
      exact inducedRep_character_eq_of_word_eq D E (hD.trans hE.symm)
    | @cons x l m hp ih =>
      intro n D E hD hE
      exact character_eq_of_cons_words D E x l m hD hE ih
    | swap x y l =>
      intro n D E hD hE
      exact character_eq_of_swap_words D E y x l hD hE
    | @trans l m p hp hq ihp ihq =>
      intro n D E hD hE
      have hpos : ∀ χ ∈ m, 0 < χ.1 := by
        intro χ hχ
        apply D.word_positive χ
        rw [hD]
        exact hp.mem_iff.mpr hχ
      have hsum : (m.map Sigma.fst).sum = n := by
        have hh := D.word_degree_sum
        rw [hD] at hh
        exact ((hp.map Sigma.fst).sum_eq).symm.trans hh
      let T := ofWord m hpos n hsum
      exact (ihp n D T hD (ofWord_word m hpos n hsum)).trans
        (ihq n T E (ofWord_word m hpos n hsum) hE)
  exact H D.word E.word hp n D E rfl rfl

/-- Equivalent induced representations obtained by permuting the ordered word of irreducible
factors. -/
def equivOfWordPerm {n : ℕ} (D E : IrreducibleInducingData F K n)
    (hp : D.word.Perm E.word) : D.inducedRep.ρ.Equiv E.inducedRep.ρ :=
  Classical.choice ((representation_equiv_iff_character_eq _ _).mpr
    (inducedRep_character_eq_of_word_perm D E hp))

end FiniteGeneralLinear.IrreducibleInducingData
