module

public import FiniteGeneralLinear.Whittaker.Classification.ParabolicWhittaker
public import FiniteGeneralLinear.Whittaker.Classification.GenericConstituents
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorCharacterSpaces

/-! # Multiplicativity of Whittaker multiplicity

## References

- Carmon2023, §4.2, Proposition 4.19 (generic constituent of
parabolic induction);
  Math738Lectures, Theorem 6.10 and Corollary 6.12; Moshe2008, Chapter 5, §5.2.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F : Type*} [Field F] [Finite F] {n : ℕ} (μ : Composition n)
  {V : Fin μ.length → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module ℂ (V i)] [∀ i, Module.Finite ℂ (V i)]
  (π : ∀ i, Representation ℂ (GeneralLinear (μ.blocksFun i) F) (V i))
  (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)

include hψ

/-- The Whittaker multiplicity of a parabolic product is the product of the multiplicities. -/
theorem finrank_vectors_parabolicProduct :
    Module.finrank ℂ (vectors (parabolicProduct μ π) ψ) =
      ∏ i, Module.finrank ℂ (vectors (π i) ψ) := by
  unfold parabolicProduct
  rw [(parabolicWhittakerEquiv μ (externalTensorFamily π) ψ hψ).finrank_eq]
  exact finrank_characterSpace_tensorFamily
    (fun i => (π i).comp (upperUnipotent (μ.blocksFun i)).subtype) (fun _ => character ψ)

/-- The equivalent multiplicity formula for Whittaker functionals, as stated in the lectures. -/
theorem finrank_functionals_parabolicProduct :
    Module.finrank ℂ (functionals (parabolicProduct μ π) ψ) =
      ∏ i, Module.finrank ℂ (functionals (π i) ψ) := by
  simp only [finrank_functionals, finrank_vectors_parabolicProduct μ π ψ hψ]

/-- A parabolic product is generic exactly when every factor is generic. -/
theorem parabolicProduct_generic_iff :
    IsGeneric (parabolicProduct μ π) ψ ↔ ∀ i, IsGeneric (π i) ψ := by
  simp only [isGeneric_iff_finrank_ne_zero, finrank_vectors_parabolicProduct μ π ψ hψ,
    Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left]

/-- Parabolic products preserve Whittaker type. -/
theorem parabolicProduct_whittakerType (hπ : ∀ i, IsWhittakerType (π i) ψ) :
    IsWhittakerType (parabolicProduct μ π) ψ := by
  change Module.finrank ℂ (vectors (parabolicProduct μ π) ψ) = 1
  rw [finrank_vectors_parabolicProduct μ π ψ hψ]
  exact Finset.prod_eq_one (fun i _ => hπ i)

/-- Any parabolic product of irreducible generic factors has a unique generic constituent. -/
theorem parabolicProduct_unique_generic [∀ i, Representation.IsIrreducible (π i)]
    (hπ : ∀ i, IsGeneric (π i) ψ) :
    ∃! χ : IrreducibleCharacter ℂ (GeneralLinear n F),
      IsSubrepresentation χ.representation (parabolicProduct μ π) ∧
        IsGeneric χ.representation ψ :=
  existsUnique_generic_constituent _ ψ (parabolicProduct_whittakerType μ π ψ hψ
    (fun i => irreducible_generic_whittakerType (π i) ψ hψ (hπ i)))

end FiniteGeneralLinear.Whittaker
