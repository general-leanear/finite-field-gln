module

public import FiniteGeneralLinear.ParabolicInduction.InducingData.IrreducibleDataRefinement
public import FiniteGeneralLinear.Core.OneExceptionalEntry

/-! # The refined word after retaining one inducing factor

One coarse factor is retained as a singleton word. All fine factors in
the other coarse blocks have the same cuspidal class. The increasing
refinement enumeration therefore has the form `χ^p, η, χ^q`, as used in
Carmon's Lemma 5.4.

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.IrreducibleInducingData

variable {F K : Type*} [Field F] [Field K] {n : ℕ}

/-- Refining induction while retaining one distinguished factor places it between an initial and
a terminal cuspidal power. -/
theorem refine_word_retaining_factor (B : BlockDecomposition n)
    (D : ∀ i, IrreducibleInducingData F K (B.size i)) (i : Fin B.length)
    (η χ : GeneralLinearIrreducible F K) (hi : (D i).word = [η])
    (hother : ∀ j, j ≠ i → ∀ ξ ∈ (D j).word, ξ = χ) :
    ∃ p q : ℕ, (refine B D).word = List.replicate p χ ++ [η] ++ List.replicate q χ := by
  have hmem : η ∈ (D i).word := by rw [hi]; simp
  obtain ⟨t, ht⟩ : ∃ t : Fin (D i).blocks.length,
      (⟨(D i).blocks.size t, (D i).characters t⟩ : GeneralLinearIrreducible F K) = η := by
    simpa only [word, List.mem_ofFn] using hmem
  have hlen : (D i).blocks.length = 1 := by
    simpa only [length_word, List.length_singleton] using congrArg List.length hi
  have : Subsingleton (Fin (D i).blocks.length) := by rw [hlen]; infer_instance
  let E := fun j => (D j).blocks
  let e := B.refinementOrder E
  let R := refine B D
  let j : Fin R.blocks.length := e.symm (toLex ⟨i, t⟩)
  let f : Fin R.blocks.length → GeneralLinearIrreducible F K :=
    fun a => ⟨R.blocks.size a, R.characters a⟩
  have hselected : f j = η := by
    change (⟨(D (e j).1).blocks.size (e j).2,
      (D (e j).1).characters (e j).2⟩ : GeneralLinearIrreducible F K) = η
    rw [show e j = toLex ⟨i, t⟩ from e.apply_symm_apply _]
    exact ht
  have hunique (a : B.RefinedLabels E) (ha : a.1 = i) : a = toLex ⟨i, t⟩ := by
    obtain ⟨i', t'⟩ := a
    change i' = i at ha
    subst i'
    exact congrArg (fun s => (toLex ⟨i, s⟩ : B.RefinedLabels E)) (Subsingleton.elim t' t)
  have hrest : ∀ a, a ≠ j → f a = χ := by
    intro a ha
    by_cases hai : (e a).1 = i
    · have haj : a = j := e.injective
        ((hunique (e a) hai).trans (e.apply_symm_apply (toLex ⟨i, t⟩)).symm)
      exact (ha haj).elim
    · apply hother (e a).1 hai (f a)
      change f a ∈ List.ofFn (fun s =>
        (⟨(D (e a).1).blocks.size s, (D (e a).1).characters s⟩ :
          GeneralLinearIrreducible F K))
      exact List.mem_ofFn.mpr ⟨(e a).2, rfl⟩
  refine ⟨j.val, R.blocks.length - j.val - 1, ?_⟩
  change List.ofFn f = _
  rw [ofFn_one_exception χ f j hrest, hselected]

end FiniteGeneralLinear.IrreducibleInducingData
