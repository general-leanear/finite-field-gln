module

public import FiniteGeneralLinear.Modular.Constituents.ModularConstituents
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.ProductIrreducibles

/-!
# Product constituents in arbitrary characteristic

A nonzero first-factor intertwiner gives a nonzero multiplicity space for the
second group. A finite-dimensional irreducible subrepresentation of that
space yields a nonzero external-tensor intertwiner, without assuming
semisimplicity of either group representation. In particular, an irreducible
product representation is a quotient of an external tensor product of
irreducible representations of the two factors.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G H U V : Type*} [Field k] [Group G] [Group H]
  [AddCommGroup U] [Module k U] [Module.Finite k U]
  [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- A first-factor constituent extends to a nonzero intertwiner from an
external tensor product with an irreducible second-factor representation. -/
theorem exists_product_constituent_modular (σ : Representation k G U)
    (ρ : Representation k (G × H) V)
    (A : σ.IntertwiningMap (ρ.comp (MonoidHom.inl G H))) (hA : A ≠ 0) :
    ∃ T : Subrepresentation (multiplicityRepresentation σ ρ),
      Representation.IsIrreducible T.toRepresentation ∧
      ∃ B : (externalTensor σ T.toRepresentation).IntertwiningMap ρ, B ≠ 0 := by
  let : Nontrivial (σ.IntertwiningMap (ρ.comp (MonoidHom.inl G H))) := ⟨⟨A, 0, hA⟩⟩
  obtain ⟨T, hT⟩ := exists_irreducible_subrepresentation_modular (multiplicityRepresentation σ ρ)
  let := hT
  exact ⟨T, hT, productEvaluation σ ρ T.toRepresentation (subrepresentationInclusion T),
    productEvaluation_ne_zero _ _ _ _
      (subrepresentationInclusion_ne_zero (multiplicityRepresentation σ ρ) T)⟩

/-- Every finite-dimensional irreducible product representation is a quotient
of an external tensor product of irreducibles, in arbitrary characteristic. -/
theorem exists_product_irreducible_quotient_modular (ρ : Representation k (G × H) V)
    [Representation.IsIrreducible ρ] :
    ∃ S : Subrepresentation (ρ.comp (MonoidHom.inl G H)),
      ∃ T : Subrepresentation (multiplicityRepresentation S.toRepresentation ρ),
        Representation.IsIrreducible S.toRepresentation ∧
          Representation.IsIrreducible T.toRepresentation ∧
            ∃ A : (externalTensor S.toRepresentation T.toRepresentation).IntertwiningMap ρ,
              Function.Surjective A := by
  let : Nontrivial V := irreducible_nontrivial ρ
  obtain ⟨S, hS⟩ := exists_irreducible_subrepresentation_modular
    (ρ.comp (MonoidHom.inl G H))
  let := hS
  obtain ⟨T, hT, A, hA⟩ := exists_product_constituent_modular S.toRepresentation ρ
    (subrepresentationInclusion S) (subrepresentationInclusion_ne_zero _ S)
  exact ⟨S, T, hS, hT, A,
    (Representation.IsIrreducible.surjective_or_eq_zero A).resolve_right hA⟩

end FiniteGeneralLinear
