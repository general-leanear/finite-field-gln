module

public import FiniteGeneralLinear.Modular.Constituents.ModularInducingData
public import FiniteGeneralLinear.Modular.CuspidalData.ModularCuspidalRefinement
public import FiniteGeneralLinear.Modular.CuspidalData.ModularCuspidalEmpty

/-!
# Existence of cuspidal inducing data in nondefining characteristic

Every finite-dimensional irreducible representation of a finite general
linear group is a subquotient of a parabolic induction of irreducible
cuspidal factors when the base-field cardinality is nonzero in the
coefficient field. The proof refines proper irreducible inducing data by
induction on the degree and uses induction in stages. Subquotient inducing
labels need not be unique in modular characteristic.
-/

@[expose] public section

noncomputable section
namespace FiniteGeneralLinear
universe u v z

variable {F : Type v} {k : Type u} [Field F] [Finite F] [Field k]

/-- The positive-degree recursion for carriers in the coefficient universe. -/
private theorem exists_modular_cuspidal_inducing_data_pos_same_universe
    (hq : (Nat.card F : k) ≠ 0) {n : ℕ} {V : Type u}
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    (hn : 0 < n) (ρ : Representation k (GeneralLinear n F) V)
    [Representation.IsIrreducible ρ] :
    ∃ D : ModularCuspidalData F k n, D.Supports ρ := by
  classical
  induction n using Nat.strong_induction_on generalizing V with | ind n ih =>
  by_cases hc : IsCuspidal ρ
  · obtain ⟨D, hD, _⟩ := ModularCuspidalData.exists_support_of_isCuspidal hn ρ hc
    exact ⟨D, hD⟩
  obtain ⟨μ, hμ, cs, hρ⟩ := exists_proper_modular_irreducible_parabolic_inducing_data hq ρ hc
  have hlt (i) : μ.blocksFun i < n := by
    apply (Composition.ne_single_iff hn).mp _ i
    intro he
    rw [he, Composition.single_length] at hμ
    omega
  have hex (i) : ∃ D : ModularCuspidalData F k (μ.blocksFun i),
      D.Supports (cs i).representation :=
    ih _ (hlt i) (μ.blocks_pos (μ.blocksFun_mem_blocks i)) (cs i).representation
  choose D hD using hex
  let B := BlockDecomposition.ofComposition μ
  refine ⟨ModularCuspidalData.refine B D, ?_⟩
  exact hρ.trans (ModularCuspidalData.supports_induction B D (fun i => (cs i).representation) hD)

/-- Transport positive-degree support to an arbitrary finite-dimensional carrier. -/
private theorem exists_modular_cuspidal_inducing_data_pos
    (hq : (Nat.card F : k) ≠ 0) {n : ℕ} {V : Type z}
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    (hn : 0 < n) (ρ : Representation k (GeneralLinear n F) V)
    [Representation.IsIrreducible ρ] :
    ∃ D : ModularCuspidalData F k n, D.Supports ρ := by
  let c := IrreducibleRepresentationClass.ofRepresentation ρ
  obtain ⟨e⟩ := (IrreducibleRepresentationClass.ofRepresentation_eq_iff ρ c.representation).mp
    (IrreducibleRepresentationClass.ofRepresentation_representation c).symm
  obtain ⟨D, hD⟩ := exists_modular_cuspidal_inducing_data_pos_same_universe hq hn c.representation
  exact ⟨D, (IsSubrepresentation.of_equiv e).isSubquotient.trans hD⟩

/-- Every irreducible general-linear representation has cuspidal inducing
data in nondefining characteristic, including degree zero. -/
theorem exists_modular_cuspidal_inducing_data
    (hq : (Nat.card F : k) ≠ 0) {n : ℕ} {V : Type z}
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    (ρ : Representation k (GeneralLinear n F) V) [Representation.IsIrreducible ρ] :
    ∃ D : ModularCuspidalData F k n, D.Supports ρ := by
  by_cases hn : n = 0
  · subst n
    exact ⟨ModularCuspidalData.empty, ModularCuspidalData.empty_supports ρ⟩
  · exact exists_modular_cuspidal_inducing_data_pos hq (Nat.pos_of_ne_zero hn) ρ

end FiniteGeneralLinear
