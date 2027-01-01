module

public import FiniteGeneralLinear.ParabolicInduction.InducingData.IrreducibleDataPowers
public import FiniteGeneralLinear.ParabolicInduction.Products.ParabolicCommutativity

/-! # Regrouping and interchanging products of irreducible factors

Associativity follows by induction in stages and preservation of the
ordered inducing word. Interchanging two products uses the source's
transpose argument for the coarse two-block parabolic, followed by the
same coordinate comparison. Cuspidality is not assumed for these factors.

## References

- Carmon2023, §5.1, branching tables (5.1)–(5.2), and Lemmas 5.2–5.4
(cuspidal Speh and Steinberg
  induction).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.IrreducibleInducingData

variable {F K : Type*} [Field F] [Field K] {n : ℕ}

theorem refine_word_two (B : BlockDecomposition n) (hB : B.length = 2)
    (D : ∀ i, IrreducibleInducingData F K (B.size i)) :
    (refine B D).word =
      (D (Fin.cast hB.symm 0)).word ++ (D (Fin.cast hB.symm 1)).word := by
  rcases B with ⟨l, s, x⟩
  change l = 2 at hB
  subst l
  exact ofFn_twoFamilyEnumeration (fun i => (D i).blocks.length)
    (fun a => (⟨(D a.1).blocks.size a.2, (D a.1).characters a.2⟩ :
      GeneralLinearIrreducible F K))

variable {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)

theorem pair_assoc_character
    (D : IrreducibleInducingData F K a) (E : IrreducibleInducingData F K b)
    (T : IrreducibleInducingData F K c) :
    (pair (by omega : 0 < a + b) hc (pair ha hb D E) T).inducedRep.ρ.character =
      (degreeEquiv (Nat.add_assoc a b c).symm
        (pair ha (by omega : 0 < b + c) D (pair hb hc E T))).inducedRep.ρ.character := by
  apply inducedRep_character_eq_of_word_eq
  rw [pair_word, pair_word, degreeEquiv_word, pair_word, pair_word, List.append_assoc]

variable [Finite F] [CharZero K] [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] in
theorem refinement_bundled_character (B : BlockDecomposition n)
    (D : ∀ i, IrreducibleInducingData F K (B.size i)) :
    (B.induction (externalTensorFamily (fun i => (D i).inducedRep.ρ))).character =
      (refine B D).inducedRep.ρ.character :=
  Representation.char_iso (refinementEquiv B D)

/-- The source's reversal of the coarse parabolic, before regrouping its fine blocks. -/
theorem refine_reverse_character (B : BlockDecomposition n)
    (D : ∀ i, IrreducibleInducingData F K (B.size i)) :
    (refine B D).inducedRep.ρ.character =
      (refine B.reverse (fun i => D i.rev)).inducedRep.ρ.character := by
  let V : Fin B.length → Type _ := fun i => (D i).inducedRep
  let π : ∀ i, Representation K (GeneralLinear (B.size i) F) (V i) :=
    fun i => (D i).inducedRep.ρ
  exact (refinement_bundled_character B D).symm.trans
    ((Representation.char_iso (B.inductionReverseEquiv π)).trans
      (refinement_bundled_character B.reverse (fun i => D i.rev)))

theorem pair_comm_character
    (D : IrreducibleInducingData F K a) (E : IrreducibleInducingData F K b) :
    (pair ha hb D E).inducedRep.ρ.character =
      (degreeEquiv (Nat.add_comm b a) (pair hb ha E D)).inducedRep.ρ.character := by
  let B := pairBlocks ha hb
  let P := pairFactors ha hb D E
  let R := refine B.reverse (fun i => P i.rev)
  let Q := degreeEquiv (Nat.add_comm b a) (pair hb ha E D)
  have hw : R.word = Q.word := by
    rw [refine_word_two B.reverse rfl, degreeEquiv_word, pair_word]
    rfl
  exact (refine_reverse_character B P).trans (inducedRep_character_eq_of_word_eq R Q hw)

end FiniteGeneralLinear.IrreducibleInducingData
