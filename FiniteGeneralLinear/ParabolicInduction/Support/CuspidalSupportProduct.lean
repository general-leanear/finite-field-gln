module

public import FiniteGeneralLinear.ParabolicInduction.Support.CuspidalSupport

/-!
# Cuspidal support of a parabolic constituent

Every irreducible constituent of a product of irreducibles has the sum of their
cuspidal supports. In particular, all irreducible inducing factors of a
homogeneous constituent are homogeneous for the same cuspidal class.

## References

- Carmon2023, Theorem 3.18, Proposition 3.22, Definition 3.23 and
Corollaries 3.25–3.27 (cuspidal
  supports and homogeneous factorization); Math738Lectures, Chapter 4, section on cuspidal
  representations.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F k : Type*} [Field F] [Finite F] [Field k] [CharZero k] [IsAlgClosed k]
  {n : ℕ}

namespace CuspidalData

/-- Normalizing positive blocks does not change their multiset of cuspidal classes. -/
theorem classes_eq_raw (D : CuspidalData F k n) :
    D.classes = familyMultiset (fun i => (⟨D.blocks.size i, D.characters i⟩ :
      GeneralLinearIrreducible F k)) := by
  let N := D.blocks.normalization
  let e : Fin D.composition.length ≃ Fin D.blocks.length :=
    Equiv.ofBijective N.label ⟨N.label.injective, fun j => N.covers j (D.positive j)⟩
  let f := fun i => (⟨D.blocks.size i, D.characters i⟩ : GeneralLinearIrreducible F k)
  have hclass (i) : generalLinearIrreducibleClass (D.factors i) = f i := by
    apply congrArg (Sigma.mk (D.blocks.size i))
    apply Subtype.ext
    exact IrreducibleCharacter.representation_character (D.characters i)
  apply LabelMatching.multiset_eq
    (f := fun i => generalLinearIrreducibleClass (D.normalizedFactors i)) (g := f)
  refine ⟨e, fun i => ?_⟩
  rw [← hclass]
  apply (generalLinearIrreducibleClass_eq_iff _ _).mpr
  exact ⟨N.size_eq i, ⟨Representation.Equiv.refl _⟩⟩

/-- Flattening inducing data adds their multisets of cuspidal classes. -/
theorem classes_refine (B : BlockDecomposition n) (D : ∀ i, CuspidalData F k (B.size i)) :
    (refine B D).classes = ∑ i, (D i).classes := by
  rw [classes_eq_raw, familyMultiset_eq_sum]
  simp_rw [classes_eq_raw, familyMultiset_eq_sum]
  let f := fun a : B.RefinedLabels (fun i => (D i).blocks) =>
    ({⟨(D a.1).blocks.size a.2, (D a.1).characters a.2⟩} : Multiset (GeneralLinearIrreducible F k))
  change (∑ a, f (B.refinementOrder (fun i => (D i).blocks) a)) =
    ∑ i, ∑ j, f (toLex ⟨i, j⟩)
  exact (Equiv.sum_comp (B.refinementOrder (fun i => (D i).blocks)).toEquiv f).trans
    (Fintype.sum_sigma f)

end CuspidalData

variable (μ : Composition n) {V : Fin μ.length → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, Module.Finite k (V i)]
  {W : Type*} [AddCommGroup W] [Module k W] [Module.Finite k W]

/-- Cuspidal support is additive on every irreducible constituent of a parabolic product. -/
theorem cuspidalSupport_of_parabolic_constituent
    (π : ∀ i, Representation k (GeneralLinear (μ.blocksFun i) F) (V i))
    [∀ i, Representation.IsIrreducible (π i)]
    (ρ : Representation k (GeneralLinear n F) W) [Representation.IsIrreducible ρ]
    (hρ : IsSubrepresentation ρ (parabolicProduct μ π)) :
    cuspidalSupport ρ = ∑ i, cuspidalSupport (π i) := by
  choose D hD using fun i => exists_cuspidal_inducing_data (π i)
  let B := BlockDecomposition.ofComposition μ
  have hR : (CuspidalData.refine B D).Supports ρ :=
    hρ.trans (CuspidalData.supports_induction (V := V) B D π hD)
  rw [cuspidalSupport_eq ρ _ hR]
  erw [CuspidalData.classes_refine B D]
  change (∑ i : Fin μ.length, (D i).classes) = ∑ i, cuspidalSupport (π i)
  apply Finset.sum_congr rfl
  intro i _
  exact (cuspidalSupport_eq (V := V i) (π i) (D i) (hD i)).symm

/-- Corollary 3.27 for irreducible inducing factors: homogeneity passes to each factor. -/
theorem homogeneous_parabolic_factors
    (π : ∀ i, Representation k (GeneralLinear (μ.blocksFun i) F) (V i))
    [∀ i, Representation.IsIrreducible (π i)]
    (ρ : Representation k (GeneralLinear n F) W) [Representation.IsIrreducible ρ]
    (χ : GeneralLinearIrreducible F k) (hhom : IsHomogeneous χ ρ)
    (hρ : IsSubrepresentation ρ (parabolicProduct μ π)) :
    ∀ i, IsHomogeneous χ (π i) := by
  intro i c hc
  apply hhom c
  rw [cuspidalSupport_of_parabolic_constituent μ π ρ hρ]
  exact Multiset.mem_of_le (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)) hc

end FiniteGeneralLinear
