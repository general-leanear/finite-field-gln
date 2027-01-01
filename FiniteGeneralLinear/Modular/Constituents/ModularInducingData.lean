module

public import FiniteGeneralLinear.Modular.CuspidalData.ModularCuspidalConstituent
public import FiniteGeneralLinear.ParabolicInduction.Products.SubquotientParabolic
public import FiniteGeneralLinear.Modular.Constituents.ModularFamilyConstituents
public import FiniteGeneralLinear.FiniteGroup.Constituents.SubrepresentationFunctors

/-!
# Modular irreducible parabolic inducing data

In nondefining characteristic a noncuspidal irreducible occurs as a
subquotient of a proper parabolic induction whose individual Levi factors
are irreducible. This is the recursive step in constructing cuspidal support;
it uses subquotients because modular representations need not split. Over an
algebraically closed field, irreducibility of external tensor products
strengthens this to an embedding.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F k V : Type*} [Field F] [Finite F] [Field k]
  [AddCommGroup V] [Module k V] [Module.Finite k V] {n : ℕ}

/-- A noncuspidal irreducible occurs in a proper parabolic product of
irreducible factors, without assuming semisimplicity. -/
theorem exists_proper_modular_irreducible_parabolic_inducing_data
    (hq : (Nat.card F : k) ≠ 0) (ρ : Representation k (GeneralLinear n F) V)
    [Representation.IsIrreducible ρ] (hρ : ¬ IsCuspidal ρ) :
    ∃ μ : Composition n, 1 < μ.length ∧
      ∃ cs : ∀ i, IrreducibleRepresentationClass k (GeneralLinear (μ.blocksFun i) F),
        IsSubquotient ρ (parabolicProduct μ (fun i => (cs i).representation)) := by
  obtain ⟨μ, hμ, S, hS, hρ'⟩ :=
    exists_proper_modular_irreducible_levi_inducing_data hq ρ hρ
  let := hS
  obtain ⟨cs, A, hA⟩ := exists_family_irreducible_quotient_modular k S.quotient
  exact ⟨μ, hμ, cs, hρ'.subquotient_of_parabolic_refinement μ
    (IsSubquotient.of_surjective A hA)⟩

/-- Over an algebraically closed field, the irreducible Levi data factor
as a tensor product and give an actual parabolic embedding. -/
theorem exists_proper_modular_irreducible_parabolic_embedding [IsAlgClosed k]
    (hq : (Nat.card F : k) ≠ 0) (ρ : Representation k (GeneralLinear n F) V)
    [Representation.IsIrreducible ρ] (hρ : ¬ IsCuspidal ρ) :
    ∃ μ : Composition n, 1 < μ.length ∧
      ∃ cs : ∀ i, IrreducibleRepresentationClass k (GeneralLinear (μ.blocksFun i) F),
        IsSubrepresentation ρ (parabolicProduct μ (fun i => (cs i).representation)) := by
  obtain ⟨μ, hμ, S, hS, hρ'⟩ :=
    exists_proper_modular_irreducible_levi_inducing_data hq ρ hρ
  let := hS
  obtain ⟨cs, ⟨e⟩⟩ := exists_family_irreducible_equiv_modular k S.quotient
  refine ⟨μ, hμ, cs, ?_⟩
  have he := (IsSubrepresentation.of_equiv e.symm).comp (leviProjection μ)
  exact hρ'.trans (he.coind (parabolic μ).subtype)

end FiniteGeneralLinear
