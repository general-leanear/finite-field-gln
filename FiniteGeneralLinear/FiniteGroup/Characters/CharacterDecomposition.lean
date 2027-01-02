module

public import FiniteGeneralLinear.FiniteGroup.Constituents.Constituents
public import FiniteGeneralLinear.FiniteGroup.Characters.IrreducibleCharacters

/-!
# Character decomposition and multiplicities

Every finite-dimensional finite-group character is a sum of irreducible
characters. Its coefficients are the dimensions of the corresponding
intertwining spaces.

## References

- Related irreducible decomposition and multiplicities: Carmon2023,
§2.1, Theorem 2.5, and Theorem
  3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped BigOperators

variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Module.Finite k W]

/-- Characters add under direct sums. -/
theorem character_prod (ρ : Representation k G V) (σ : Representation k G W) :
    (ρ.prod σ).character = ρ.character + σ.character := by
  funext g
  exact LinearMap.trace_prodMap' (ρ g) (σ g)

/-- Complementary invariant subspaces give an additive character decomposition. -/
theorem character_eq_add_of_isCompl (ρ : Representation k G V)
    (S T : Subrepresentation ρ) (h : IsCompl S T) :
    ρ.character = S.toRepresentation.character + T.toRepresentation.character :=
  (Representation.char_iso (subrepresentationComplementEquiv S T h)).symm.trans
    (character_prod S.toRepresentation T.toRepresentation)

variable [Finite G] [CharZero k] [IsAlgClosed k]

omit [IsAlgClosed k] in
/-- Irreducible characters span the character of every finite-dimensional representation. -/
theorem character_mem_span_irreducibles (ρ : Representation k G V) :
    ρ.character ∈ Submodule.span k (Set.range fun χ : IrreducibleCharacter k G => χ.val) := by
  classical
  suffices ∀ d, Module.finrank k V = d → ρ.character ∈
      Submodule.span k (Set.range fun χ : IrreducibleCharacter k G => χ.val) from this _ rfl
  intro d hd
  induction d using Nat.strong_induction_on generalizing V with | ind d ih =>
  cases subsingleton_or_nontrivial V with
  | inl hV =>
    let := hV
    have hzero : ρ.character = 0 := by
      funext g
      change LinearMap.trace k V (ρ g) = 0
      rw [Subsingleton.elim (ρ g) 0, map_zero]
    rw [hzero]
    exact Submodule.zero_mem _
  | inr hV =>
    let := hV
    let : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    obtain ⟨S, hS⟩ := exists_irreducible_subrepresentation ρ
    let := hS
    obtain ⟨T, hST⟩ := exists_isCompl S
    have hS0 : S.toSubmodule ≠ ⊥ :=
      S.toSubmodule.nontrivial_iff_ne_bot.mp (irreducible_nontrivial S.toRepresentation)
    have hTtop : T.toSubmodule ≠ ⊤ := by
      intro htop
      have hdis := (subrepresentation_isCompl hST).disjoint
      rw [htop, disjoint_top] at hdis
      exact hS0 hdis
    have hdim : Module.finrank k T.toSubmodule < d :=
      (Submodule.finrank_lt hTtop).trans_eq hd
    have hT := ih _ hdim T.toRepresentation rfl
    rw [character_eq_add_of_isCompl ρ S T hST]
    apply Submodule.add_mem _ _ hT
    exact Submodule.subset_span ⟨IrreducibleCharacter.ofRepresentation S.toRepresentation, rfl⟩

omit [IsAlgClosed k] in
/-- The character coefficient equals the multiplicity, as an integer in the coefficient field. -/
theorem coefficient_eq_finrank [Fintype G] (χ : IrreducibleCharacter k G)
    (ρ : Representation k G V) :
    χ.coefficient ρ.character = (Module.finrank k (χ.representation.IntertwiningMap ρ) : k) := by
  let : Invertible (Nat.card G : k) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have h := Representation.card_inv_mul_sum_char_mul_char_eq_finrank χ.representation ρ
  simpa only [IrreducibleCharacter.coefficient, LinearMap.coe_mk, AddHom.coe_mk,
    IrreducibleCharacter.representation_character] using h

/-- The irreducible-character expansion, with actual multiplicity coefficients. -/
theorem character_eq_sum_irreducibles (ρ : Representation k G V) :
    ρ.character = ∑ χ : IrreducibleCharacter k G,
      (Module.finrank k (χ.representation.IntertwiningMap ρ) : k) • χ.val := by
  classical
  let := Fintype.ofFinite G
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp
    (character_mem_span_irreducibles ρ)
  have hcoeff (χ : IrreducibleCharacter k G) :
      a χ = (Module.finrank k (χ.representation.IntertwiningMap ρ) : k) := by
    have h := congrArg χ.coefficient ha
    simpa [map_sum, IrreducibleCharacter.coefficient_character, coefficient_eq_finrank] using h
  rw [← ha]
  apply Finset.sum_congr rfl
  intro χ _
  rw [hcoeff]

end FiniteGeneralLinear
