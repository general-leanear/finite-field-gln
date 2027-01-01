module

public import FiniteGeneralLinear.Whittaker.Classification.ParabolicMultiplicity
public import FiniteGeneralLinear.Whittaker.Classification.CuspidalGeneric
public import FiniteGeneralLinear.ParabolicInduction.Support.CuspidalSupport
public import FiniteGeneralLinear.ParabolicInduction.CuspidalData.CuspidalReordering
public import FiniteGeneralLinear.ParabolicInduction.CuspidalData.CuspidalBundledInduction
public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterSpaceEquivalence

/-! # Generic irreducibles are classified by cuspidal support

## References

- Math738Lectures, Theorem 6.15 and Corollary 6.5; Carmon2023, §4.2;
Moshe2008, Chapter 5, §5.2.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F V W : Type*} [Field F] {n : ℕ}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Equivalence of representations preserves the Whittaker space. -/
def vectorsEquiv {π : Representation ℂ (GeneralLinear n F) V}
    {σ : Representation ℂ (GeneralLinear n F) W} (e : π.Equiv σ) (ψ : AddChar F ℂ) :
    vectors π ψ ≃ₗ[ℂ] vectors σ ψ :=
  characterSpaceEquiv (representationCompEquiv (upperUnipotent n).subtype e) (character ψ)

variable [Finite F]

/-- The positive-degree form of cuspidal multiplicity one. -/
theorem irreducible_cuspidal_whittakerType_of_pos [Module.Finite ℂ V]
    (hn : 0 < n) (π : Representation ℂ (GeneralLinear n F) V)
    [Representation.IsIrreducible π] (hπ : IsCuspidal π)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) : IsWhittakerType π ψ := by
  cases n with
  | zero => omega
  | succ n => exact irreducible_cuspidal_whittakerType π hπ ψ hψ

/-- Every cuspidal induction has Whittaker multiplicity one, including the empty product. -/
theorem cuspidalData_whittakerType (D : CuspidalData F ℂ n)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) : IsWhittakerType (V := D.Space) D.induced ψ := by
  change Module.finrank ℂ (vectors (V := D.Space) D.induced ψ) = 1
  rw [(vectorsEquiv (V := D.Space)
    (W := ParabolicInductionSpace D.composition (externalTensorFamily D.normalizedFactors))
    D.normalizedEquiv ψ).finrank_eq]
  exact parabolicProduct_whittakerType D.composition D.normalizedFactors ψ hψ
    (fun i => irreducible_cuspidal_whittakerType_of_pos
      (D.composition.blocks_pos (D.composition.blocksFun_mem_blocks i))
      (D.normalizedFactors i) (D.normalized_cuspidal i) ψ hψ)

/-- Each cuspidal multiset has exactly one generic irreducible isomorphism class. -/
theorem existsUnique_generic_of_cuspidalSupport (D : CuspidalData F ℂ n)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) :
    ∃! χ : IrreducibleCharacter ℂ (GeneralLinear n F),
      IsGeneric χ.representation ψ ∧ cuspidalSupport χ.representation = D.classes := by
  obtain ⟨χ, hχ, huniq⟩ := existsUnique_generic_constituent
    (V := D.inducedRep) D.inducedRep.ρ ψ
    (cuspidalData_whittakerType D ψ hψ)
  refine ⟨χ, ⟨hχ.2, cuspidalSupport_eq χ.representation D hχ.1⟩, ?_⟩
  intro η hη
  obtain ⟨E, hE⟩ := exists_cuspidal_inducing_data η.representation
  have he : E.classes = D.classes :=
    (cuspidalSupport_eq η.representation E hE).symm.trans hη.2
  exact huniq η ⟨IsSubrepresentation.trans
    (U := Fin η.dimension → ℂ) (V := E.Space) (W := D.Space) hE
    (IsSubrepresentation.of_equiv (V := E.Space) (W := D.Space)
      (E.equivOfClassesEq D he)), hη.1⟩

/-- Generic irreducible characters with the same cuspidal support coincide. -/
theorem generic_character_eq_of_support_eq
    (χ η : IrreducibleCharacter ℂ (GeneralLinear n F)) (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (hχ : IsGeneric χ.representation ψ) (hη : IsGeneric η.representation ψ)
    (he : cuspidalSupport χ.representation = cuspidalSupport η.representation) : χ = η := by
  obtain ⟨D, hD⟩ := exists_cuspidal_inducing_data χ.representation
  obtain ⟨ζ, _, huniq⟩ := existsUnique_generic_of_cuspidalSupport D ψ hψ
  have hc := cuspidalSupport_eq χ.representation D hD
  exact (huniq χ ⟨hχ, hc⟩).trans (huniq η ⟨hη, he.symm.trans hc⟩).symm

end FiniteGeneralLinear.Whittaker
