module

public import FiniteGeneralLinear.Modular.CuspidalData.ModularCuspidalRefinement
public import FiniteGeneralLinear.Modular.CuspidalData.ModularCuspidalEmpty
public import FiniteGeneralLinear.FiniteGroup.TensorFamilies.TensorFamilyPair

/-!
# Cuspidal refinement of two Levi factors

Combine cuspidal embeddings of two irreducible Levi factors using the
existing refinement theorem. All remaining coarse blocks may be empty;
their trivial factors contribute no cuspidal labels. The resulting labels
are exactly the sum of the two original multisets, in arbitrary coefficient
characteristic.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.ModularCuspidalData

variable {F k : Type*} [Field F] [Finite F] [Field k] {n : ℕ}
  {V W : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Module.Finite k W]

/-- Refining a binary Levi induction preserves the two original cuspidal
multisets. Empty additional blocks contribute the empty datum. -/
theorem exists_pair_induction_embedding (B : BlockDecomposition n)
    (i j : Fin B.length) (hij : i ≠ j)
    (hempty : ∀ l, l ≠ i → l ≠ j → B.size l = 0)
    (σ : Representation k (GeneralLinear (B.size i) F) V)
    (τ : Representation k (GeneralLinear (B.size j) F) W)
    [Representation.IsIrreducible σ] [Representation.IsIrreducible τ]
    (Dσ : ModularCuspidalData F k (B.size i)) (hσ : Dσ.Embeds σ)
    (Dτ : ModularCuspidalData F k (B.size j)) (hτ : Dτ.Embeds τ) :
    ∃ D : ModularCuspidalData F k n,
      D.Embeds (B.induction ((externalTensor σ τ).comp
        ((Pi.evalMonoidHom _ i).prod (Pi.evalMonoidHom _ j)))) ∧
      D.classes = Dσ.classes + Dτ.classes := by
  classical
  let C := pairClass (G := fun l => GeneralLinear (B.size l) F) i j σ τ
  let M : Fin B.length → Type _ := fun l => (C l).representative
  let R : ∀ l, Representation k (GeneralLinear (B.size l) F) (M l) :=
    fun l => (C l).representation
  have hlocal : ∀ l, ∃ D : ModularCuspidalData F k (B.size l), D.Embeds (R l) ∧
      D.classes = (if l = i then Dσ.classes else 0) +
        (if l = j then Dτ.classes else 0) := by
    intro l
    by_cases hi : l = i
    · subst l
      refine ⟨Dσ, ?_, by simp [hij]⟩
      exact (IsSubrepresentation.of_equiv
        (pairClass_first (G := fun l => GeneralLinear (B.size l) F) i j hij σ τ)).trans hσ
    by_cases hj : l = j
    · subst l
      refine ⟨Dτ, ?_, by simp [hij.symm]⟩
      exact (IsSubrepresentation.of_equiv
        (pairClass_second (G := fun l => GeneralLinear (B.size l) F) i j σ τ)).trans hτ
    · obtain ⟨D, hD, hc⟩ := exists_empty_embedding (hempty l hi hj) (R l)
      exact ⟨D, hD, by simp [hc, hi, hj]⟩
  choose D hD hc using hlocal
  refine ⟨refine B D, ?_, ?_⟩
  · let e := pairClassesEquiv (G := fun l => GeneralLinear (B.size l) F) i j hij σ τ
    let u := coindEquiv B.parabolic.subtype (representationCompEquiv B.projection e.symm)
    exact (IsSubrepresentation.of_equiv u).trans (embeds_induction B D R hD)
  · rw [classes_refine]
    simp_rw [hc]
    rw [Finset.sum_add_distrib]
    simp

end FiniteGeneralLinear.ModularCuspidalData
