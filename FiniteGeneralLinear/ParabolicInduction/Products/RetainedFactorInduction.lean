module

public import FiniteGeneralLinear.ParabolicInduction.Products.RetainedFactorRefinement
public import FiniteGeneralLinear.ParabolicInduction.InducingData.IrreducibleDataComparison
public import FiniteGeneralLinear.ParabolicInduction.Support.CuspidalSupportProduct

/-! # Replacing every inducing factor except the selected one

Carmon's Lemma 5.4 retains one irreducible factor and embeds all the
others into cuspidal products. Induction in stages gives an actual
embedding of the original parabolic product into a refinement with word
`χ^p, η, χ^q`.

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F K : Type*} [Field F] [Finite F] [Field K] [CharZero K] [IsAlgClosed K]
  {n : ℕ}

theorem CuspidalData.class_mem_classes (D : CuspidalData F K n) (i : Fin D.blocks.length) :
    (⟨D.blocks.size i, D.characters i⟩ : GeneralLinearIrreducible F K) ∈ D.classes := by
  rw [D.classes_eq_raw, familyMultiset]
  apply Multiset.mem_map.mpr
  refine ⟨i, ?_, rfl⟩
  simp

namespace IrreducibleInducingData

theorem exists_retaining_induction_factor (B : BlockDecomposition n)
    (hB : ∀ j, 0 < B.size j)
    (τ : ∀ j, IrreducibleCharacter K (GeneralLinear (B.size j) F))
    (χ : GeneralLinearIrreducible F K)
    (hhom : ∀ j, IsHomogeneous χ (τ j).representation) (i : Fin B.length) :
    ∃ D : IrreducibleInducingData F K n,
      IsSubrepresentation
        (V := InducedSpace B.parabolic
          ((externalTensorFamily (fun j => (τ j).representation)).comp B.projection))
        (W := D.inducedRep)
        (B.induction (externalTensorFamily (fun j => (τ j).representation)))
        D.inducedRep.ρ ∧
      ∃ p q : ℕ, D.word = List.replicate p χ ++ [⟨B.size i, τ i⟩] ++
        List.replicate q χ := by
  classical
  choose C hC using fun j => exists_cuspidal_inducing_data (τ j).representation
  let E : ∀ j, IrreducibleInducingData F K (B.size j) :=
    Function.update (fun j => ofCuspidal (C j)) i (single (hB i) (τ i))
  have hemb (j) : IsSubrepresentation (τ j).representation (E j).inducedRep.ρ := by
    by_cases hj : j = i
    · subst j
      have he : E i = single (hB i) (τ i) := Function.update_self _ _ _
      generalize hEi : E i = D
      have hD : D = single (hB i) (τ i) := hEi.symm.trans he
      clear hEi
      subst D
      exact IsSubrepresentation.of_equiv (singleRepEquiv (hB i) (τ i))
    · have he : E j = ofCuspidal (C j) := Function.update_of_ne hj _ _
      generalize hEj : E j = D
      have hD : D = ofCuspidal (C j) := hEj.symm.trans he
      clear hEj
      subst D
      exact hC j
  have hi : (E i).word = [⟨B.size i, τ i⟩] := by
    simp only [E, Function.update_self, single_word]
  have hother : ∀ j, j ≠ i → ∀ ξ ∈ (E j).word, ξ = χ := by
    intro j hj ξ hξ
    simp only [E, Function.update_of_ne hj] at hξ
    obtain ⟨t, ht⟩ : ∃ t : Fin (C j).blocks.length,
        (⟨(C j).blocks.size t, (C j).characters t⟩ : GeneralLinearIrreducible F K) = ξ := by
      simpa only [word, ofCuspidal, List.mem_ofFn] using hξ
    apply hhom j ξ
    rw [cuspidalSupport_eq (τ j).representation (C j) (hC j), ← ht]
    exact (C j).class_mem_classes t
  obtain ⟨p, q, hw⟩ := refine_word_retaining_factor B E i ⟨B.size i, τ i⟩ χ hi hother
  exact ⟨refine B E, induction_subrepresentation_bundled B E
    (fun j => (τ j).representation) hemb, p, q, hw⟩

end IrreducibleInducingData

end FiniteGeneralLinear
