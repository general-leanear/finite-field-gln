module

public import FiniteGeneralLinear.FiniteGroup.TensorProducts.ProductIrreducibles

/-! # Completing a first-factor constituent to a product constituent -/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G H U V : Type*} [Field k] [CharZero k] [Group G] [Group H]
  [Finite G] [Finite H] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V]

omit [Finite G] in
/-- A constituent of the first-factor restriction occurs in a product constituent.
The second factor is constructed inside the multiplicity representation.

Reference: Related product-group irreducibles: Carmon2023, Theorem
3.15 (irreducible constituents
of cell-Levi tensor products).
-/
theorem exists_product_constituent (σ : Representation k G U)
    (ρ : Representation k (G × H) V)
    (A : σ.IntertwiningMap (ρ.comp (MonoidHom.inl G H))) (hA : A ≠ 0) :
    ∃ T : Subrepresentation (multiplicityRepresentation σ ρ),
      Representation.IsIrreducible T.toRepresentation ∧
      ∃ B : (externalTensor σ T.toRepresentation).IntertwiningMap ρ, B ≠ 0 := by
  let : Nontrivial (σ.IntertwiningMap (ρ.comp (MonoidHom.inl G H))) := ⟨⟨A, 0, hA⟩⟩
  obtain ⟨T, hT⟩ := exists_irreducible_subrepresentation (multiplicityRepresentation σ ρ)
  let := hT
  exact ⟨T, hT, productEvaluation σ ρ T.toRepresentation (subrepresentationInclusion T),
    productEvaluation_ne_zero _ _ _ _
      (subrepresentationInclusion_ne_zero (multiplicityRepresentation σ ρ) T)⟩

end FiniteGeneralLinear
