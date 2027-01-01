module

public import FiniteGeneralLinear.ParabolicInduction.Branching.CuspidalBranchingStep
public import FiniteGeneralLinear.ParabolicInduction.InducingData.IrreducibleDegreeTransport

/-! # Consecutive coordinates in successive branching tables

The top row of the next crossed table is the preceding two-factor
parabolic induction. The degree equality `(a+b)-b=a` relabels its first
irreducible character; no change of ambient matrix coordinates is left
implicit in iterating the Chapter 5 induction.

## References

- Carmon2023, §5.1, branching tables (5.1)–(5.2), and Lemmas 5.2–5.4
(cuspidal Speh and Steinberg
  induction).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.CuspidalBranching

variable {a b : ℕ} (ha : 0 < a) (hb : 0 < b)

theorem composition_coordinates_consecutive :
    (composition ha hb).blocksFinEquiv =
      finSigmaFinEquiv.trans (finCongr (composition ha hb).sum_blocksFun) := by
  apply Equiv.ext
  rintro ⟨i, x⟩
  apply Fin.ext
  change ((composition ha hb).embedding i x).val =
    (finSigmaFinEquiv (n := (composition ha hb).blocksFun) ⟨i, x⟩).val
  rw [Composition.coe_embedding, finSigmaFinEquiv_apply]
  fin_cases i <;> simp [composition, Composition.sizeUpTo, Composition.blocksFun,
    Composition.length]

variable {F : Type*} [Field F] [Finite F]

/-- The successor induction carrier in consecutive cell coordinates. -/
abbrev ConsecutiveSuccessorSpace (ξ : IrreducibleCharacter ℂ (GeneralLinear a F))
    (ρ : IrreducibleCharacter ℂ (GeneralLinear b F)) :=
  InducedSpace (k := ℂ)
    (V := PiTensorProduct ℂ (fun i : Fin 2 => Fin (factorFamily ha hb ξ ρ i).dimension → ℂ))
    (consecutiveCellDecomposition (composition ha hb).blocksFun
      (composition ha hb).sum_blocksFun).parabolic
    ((externalTensorFamily (fun i => (factorFamily ha hb ξ ρ i).representation)).comp
      (consecutiveCellDecomposition (composition ha hb).blocksFun
        (composition ha hb).sum_blocksFun).projection)

omit [Finite F] in
theorem successor_induction_character_consecutive
    (ξ : IrreducibleCharacter ℂ (GeneralLinear a F))
    (ρ : IrreducibleCharacter ℂ (GeneralLinear b F)) :
    Representation.character (V := SuccessorSpace ha hb ξ ρ) (successorInduction ha hb ξ ρ) =
      Representation.character (V := ConsecutiveSuccessorSpace ha hb ξ ρ)
        ((consecutiveCellDecomposition (composition ha hb).blocksFun
          (composition ha hb).sum_blocksFun).induction
            (externalTensorFamily (fun i => (factorFamily ha hb ξ ρ i).representation))) := by
  let f (e : (Σ i : Fin (composition ha hb).length,
      Fin ((composition ha hb).blocksFun i)) ≃ Fin (a + b)) : GeneralLinear (a + b) F → ℂ :=
    let B : BlockDecomposition (a + b) :=
      ⟨(composition ha hb).length, (composition ha hb).blocksFun, e⟩
    Representation.character
      (V := InducedSpace (k := ℂ)
        (V := PiTensorProduct ℂ (fun i : Fin 2 => Fin (factorFamily ha hb ξ ρ i).dimension → ℂ))
        B.parabolic
        ((externalTensorFamily (fun i => (factorFamily ha hb ξ ρ i).representation)).comp
          B.projection))
      (B.induction (externalTensorFamily (fun i => (factorFamily ha hb ξ ρ i).representation)))
  exact congrArg f (composition_coordinates_consecutive ha hb)

omit [Finite F] in
theorem successor_predecessor_induction_character
    (ξ : IrreducibleCharacter ℂ (GeneralLinear a F))
    (ρ : IrreducibleCharacter ℂ (GeneralLinear b F)) :
    Representation.character
      (V := PredecessorSpace (by omega : 0 < a + b) hb (by omega : b ≤ a + b)
        (irreducibleDegreeEquiv (Nat.add_sub_cancel a b).symm ξ) ρ)
      (predecessorInduction (by omega : 0 < a + b) hb (by omega : b ≤ a + b)
        (irreducibleDegreeEquiv (Nat.add_sub_cancel a b).symm ξ) ρ) =
      Representation.character (V := SuccessorSpace ha hb ξ ρ)
        (successorInduction ha hb ξ ρ) := by
  rw [successor_induction_character_consecutive]
  apply consecutiveCellInduction_character_congr
  · funext i
    fin_cases i
    · exact Nat.add_sub_cancel a b
    · rfl
  · intro i
    fin_cases i
    · exact irreducibleDegreeEquiv_heq _ ξ
    · rfl

end FiniteGeneralLinear.CuspidalBranching
