module

public import FiniteGeneralLinear.ParabolicInduction.CuspidalData.CuspidalDataBasic
public import FiniteGeneralLinear.ParabolicInduction.CuspidalData.CuspidalDataRefinement

/-!
# Existence and uniqueness of cuspidal support

Proposition 3.22 and Definition 3.23. The existence proof recursively replaces
noncuspidal irreducibles by proper parabolic inducing data and flattens the
result with the proved induction-in-stages equivalence. Uniqueness follows from
the disjointness theorem for different cuspidal multisets.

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

/-- Existence for matrix realizations, proved by induction in a fixed universe. -/
theorem exists_cuspidal_inducing_data_matrix {d : ℕ}
    (ρ : Representation k (GeneralLinear n F) (Fin d → k))
    [Representation.IsIrreducible ρ] : ∃ D : CuspidalData F k n, D.Supports ρ := by
  classical
  induction n using Nat.strong_induction_on generalizing d with | ind n ih =>
  by_cases hn : n = 0
  · subst n
    exact ⟨CuspidalData.empty, CuspidalData.empty_supports ρ⟩
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  by_cases hc : IsCuspidal ρ
  · exact CuspidalData.exists_support_of_isCuspidal hn' ρ hc
  obtain ⟨μ, hμ, χ, hρ⟩ := exists_proper_irreducible_parabolic_inducing_data ρ hc
  have hlt (i) : μ.blocksFun i < n := by
    apply (Composition.ne_single_iff hn').mp _ i
    intro he
    rw [he, Composition.single_length] at hμ
    omega
  have hex (i) : ∃ D : CuspidalData F k (μ.blocksFun i), D.Supports (χ i).representation :=
    ih _ (hlt i) (χ i).representation
  choose D hD using hex
  let B := BlockDecomposition.ofComposition μ
  refine ⟨CuspidalData.refine B D, ?_⟩
  exact hρ.trans (CuspidalData.supports_induction B D (fun i => (χ i).representation) hD)

variable {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- Existence in Proposition 3.22, including the empty support in degree zero. -/
theorem exists_cuspidal_inducing_data (ρ : Representation k (GeneralLinear n F) V)
    [Representation.IsIrreducible ρ] : ∃ D : CuspidalData F k n, D.Supports ρ := by
  let χ := IrreducibleCharacter.ofRepresentation ρ
  obtain ⟨e⟩ := (irreducible_equiv_iff_character_eq ρ χ.representation).mpr (by
    rw [IrreducibleCharacter.representation_character]; rfl)
  obtain ⟨D, hD⟩ := exists_cuspidal_inducing_data_matrix χ.representation
  exact ⟨D, (IsSubrepresentation.of_equiv e).trans hD⟩

/-- Proposition 3.22: the multiset of cuspidal factors is uniquely determined. -/
theorem exists_unique_cuspidal_support (ρ : Representation k (GeneralLinear n F) V)
    [Representation.IsIrreducible ρ] :
    ∃! S : Multiset (GeneralLinearIrreducible F k),
      ∃ D : CuspidalData F k n, D.Supports ρ ∧ D.classes = S := by
  let := irreducible_nontrivial ρ
  obtain ⟨D, hD⟩ := exists_cuspidal_inducing_data ρ
  refine ⟨D.classes, ⟨D, hD, rfl⟩, ?_⟩
  rintro S ⟨E, hE, rfl⟩
  exact E.classes_eq_of_common D ρ hE hD

/-- Definition 3.23: the unique multiset of positive-degree cuspidal factors. -/
def cuspidalSupport (ρ : Representation k (GeneralLinear n F) V)
    [Representation.IsIrreducible ρ] : Multiset (GeneralLinearIrreducible F k) :=
  (exists_cuspidal_inducing_data ρ).choose.classes

/-- Every cuspidal induction containing the irreducible has its cuspidal support. -/
theorem cuspidalSupport_eq (ρ : Representation k (GeneralLinear n F) V)
    [Representation.IsIrreducible ρ] (D : CuspidalData F k n) (hD : D.Supports ρ) :
    cuspidalSupport ρ = D.classes := by
  let := irreducible_nontrivial ρ
  exact ((exists_cuspidal_inducing_data ρ).choose).classes_eq_of_common D ρ
    (exists_cuspidal_inducing_data ρ).choose_spec hD

/-- Definition 3.24 for an irreducible: all its cuspidal factors have the specified class. -/
def IsHomogeneous (χ : GeneralLinearIrreducible F k)
    (ρ : Representation k (GeneralLinear n F) V) [Representation.IsIrreducible ρ] : Prop :=
  ∀ c ∈ cuspidalSupport ρ, c = χ

end FiniteGeneralLinear
