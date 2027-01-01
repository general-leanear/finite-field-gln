module

public import FiniteGeneralLinear.ParabolicInduction.Support.CuspidalSupportSingleton

/-! # Degree bounds exclude common cuspidal support

## References

- Carmon2023, Theorem 3.18, Proposition 3.22, Definition 3.23 and
Corollaries 3.25–3.27 (cuspidal
  supports and homogeneous factorization); Math738Lectures, Chapter 4, section on cuspidal
  representations.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F k V W : Type*} [Field F] [Finite F] [Field k] [CharZero k] [IsAlgClosed k]
  [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Module.Finite k W] {n m : ℕ}

/-- Every cuspidal constituent has degree at most the degree of the ambient irreducible. -/
theorem degree_le_of_mem_cuspidalSupport (ρ : Representation k (GeneralLinear n F) V)
    [Representation.IsIrreducible ρ] {χ : GeneralLinearIrreducible F k}
    (hχ : χ ∈ cuspidalSupport ρ) : χ.1 ≤ n := by
  obtain ⟨S, hS⟩ := Multiset.exists_cons_of_mem hχ
  have he := cuspidalSupport_degree_sum ρ
  rw [hS, Multiset.map_cons, Multiset.sum_cons] at he
  omega

/-- A cuspidal representation has support disjoint from every irreducible of smaller degree. -/
theorem disjoint_cuspidalSupport_of_isCuspidal_of_lt
    (π : Representation k (GeneralLinear n F) V)
    (σ : Representation k (GeneralLinear m F) W)
    [Representation.IsIrreducible π] [Representation.IsIrreducible σ]
    (hπ : IsCuspidal π) (hmn : m < n) : Disjoint (cuspidalSupport π) (cuspidalSupport σ) := by
  classical
  rw [cuspidalSupport_of_isCuspidal π (by omega) hπ, Multiset.singleton_disjoint]
  intro h
  have he := degree_le_of_mem_cuspidalSupport σ h
  change n ≤ m at he
  omega

end FiniteGeneralLinear
