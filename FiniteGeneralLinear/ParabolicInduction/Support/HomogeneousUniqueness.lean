module

public import FiniteGeneralLinear.ParabolicInduction.Support.HomogeneousFactorization
public import FiniteGeneralLinear.ParabolicInduction.Support.HomogeneousMatching

/-!
# Uniqueness of homogeneous factorization

Corollary 3.26: the multiset of positive homogeneous irreducible factors is unique.

## References

- Carmon2023, Theorem 3.18, Proposition 3.22, Definition 3.23 and
Corollaries 3.25–3.27 (cuspidal
  supports and homogeneous factorization); Math738Lectures, Chapter 4, section on cuspidal
  representations.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F k : Type*} [Field F] [Finite F] [Field k] [CharZero k] [IsAlgClosed k] {n : ℕ}

namespace HomogeneousFactorization

variable (D : HomogeneousFactorization F k n)

/-- The standard composition obtained from a homogeneous block decomposition. -/
abbrev composition := D.blocks.normalization.composition

/-- Homogeneous factors transported to the normalized block degrees. -/
abbrev normalizedFactors :=
  D.blocks.normalization.factors (fun i => (D.characters i).representation)

instance (i : Fin D.composition.length) : Representation.IsIrreducible (D.normalizedFactors i) :=
  (irreducible_comp_groupEquiv_iff (generalLinearCongr (D.blocks.normalization.size_eq i))
    (D.characters (D.blocks.normalization.label i)).representation).mp inferInstance

/-- Normalizing coordinates preserves the induced representation. -/
def normalizedEquiv : Representation.Equiv D.induced
    (parabolicProduct D.composition D.normalizedFactors) :=
  D.blocks.normalization.productInductionEquiv (fun i => (D.characters i).representation)

instance isIrreducible_normalized :
    Representation.IsIrreducible
      (V := ParabolicInductionSpace D.composition (externalTensorFamily D.normalizedFactors))
      (parabolicProduct D.composition D.normalizedFactors) :=
  (irreducible_equiv_iff D.normalizedEquiv).mp D.isIrreducible_induced

/-- The labels transported to the positive composition. -/
def normalizedLabels (i : Fin D.composition.length) : GeneralLinearIrreducible F k :=
  D.labels (D.blocks.normalization.label i)

theorem normalizedLabels_injective : Function.Injective D.normalizedLabels :=
  D.labels_injective.comp D.blocks.normalization.label.injective

theorem normalized_homogeneous (i : Fin D.composition.length) :
    IsHomogeneous (D.normalizedLabels i) (D.normalizedFactors i) := by
  intro c hc
  let N := D.blocks.normalization
  have hi : Representation.IsIrreducible
      ((D.characters (N.label i)).representation.comp
        (generalLinearCongr (N.size_eq i)).toMonoidHom) :=
    inferInstanceAs (Representation.IsIrreducible (D.normalizedFactors i))
  have hs := cuspidalSupport_degree_transport (N.size_eq i)
    (D.characters (N.label i)).representation
  change cuspidalSupport (D.normalizedFactors i) = _ at hs
  rw [hs] at hc
  exact D.homogeneous (N.label i) c hc

/-- Coordinate normalization preserves the multiset of homogeneous factors. -/
theorem normalized_classes : inducingClasses D.normalizedFactors = D.classes := by
  let N := D.blocks.normalization
  let e : Fin D.composition.length ≃ Fin D.blocks.length :=
    Equiv.ofBijective N.label ⟨N.label.injective, fun j => N.covers j (D.positive j)⟩
  apply LabelMatching.multiset_eq
  refine ⟨e, fun i => ?_⟩
  have hclass : generalLinearIrreducibleClass (D.characters (N.label i)).representation =
      (⟨D.blocks.size (N.label i), D.characters (N.label i)⟩ : GeneralLinearIrreducible F k) := by
    apply congrArg (Sigma.mk _)
    apply Subtype.ext
    exact IrreducibleCharacter.representation_character _
  change generalLinearIrreducibleClass (D.normalizedFactors i) =
    (⟨D.blocks.size (N.label i), D.characters (N.label i)⟩ : GeneralLinearIrreducible F k)
  rw [← hclass]
  apply (generalLinearIrreducibleClass_eq_iff _ _).mpr
  exact ⟨N.size_eq i, ⟨Representation.Equiv.refl _⟩⟩

/-- Equivalent homogeneous factorizations have the same factor multiset. -/
theorem classes_eq_of_equiv (E : HomogeneousFactorization F k n)
    (e : Representation.Equiv D.induced E.induced) : D.classes = E.classes := by
  let t := D.normalizedEquiv.symm.trans (e.trans E.normalizedEquiv)
  let := irreducible_nontrivial
    (U := ParabolicInductionSpace D.composition (externalTensorFamily D.normalizedFactors))
    (parabolicProduct D.composition D.normalizedFactors)
  have h := (IsSubrepresentation.of_equiv
    (V := ParabolicInductionSpace D.composition (externalTensorFamily D.normalizedFactors))
    (W := ParabolicInductionSpace E.composition (externalTensorFamily E.normalizedFactors))
    t).finrank_ne_zero
  have he := homogeneous_products_classes_eq_of_intertwining_ne_zero
    D.normalizedFactors E.normalizedFactors D.normalizedLabels E.normalizedLabels
    D.normalizedLabels_injective E.normalizedLabels_injective
    D.normalized_homogeneous E.normalized_homogeneous h
  rwa [D.normalized_classes, E.normalized_classes] at he

end HomogeneousFactorization

/-- Corollary 3.26, including uniqueness up to permutation and factor equivalence. -/
theorem exists_unique_homogeneous_factorization_classes {V : Type*}
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    (ρ : Representation k (GeneralLinear n F) V) [Representation.IsIrreducible ρ] :
    ∃! S : Multiset (GeneralLinearIrreducible F k),
      ∃ D : HomogeneousFactorization F k n, Nonempty (ρ.Equiv D.induced) ∧ D.classes = S := by
  obtain ⟨D, ⟨e⟩⟩ := exists_homogeneous_factorization ρ
  refine ⟨D.classes, ⟨D, ⟨e⟩, rfl⟩, ?_⟩
  rintro S ⟨E, ⟨f⟩, rfl⟩
  exact E.classes_eq_of_equiv D (f.symm.trans e)

end FiniteGeneralLinear
