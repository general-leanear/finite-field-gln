module

public import FiniteGeneralLinear.ParabolicInduction.Support.CuspidalSupportProduct

/-!
# Degrees and transport of cuspidal support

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
  [AddCommGroup W] [Module k W] [Module.Finite k W] {n : ℕ}

/-- The degrees of cuspidal inducing factors add up to the ambient degree. -/
theorem CuspidalData.classes_degree_sum (D : CuspidalData F k n) :
    (D.classes.map Sigma.fst).sum = n := by
  rw [D.classes_eq_raw]
  simp only [familyMultiset, Multiset.map_map, Function.comp_def]
  exact D.blocks.sum_size

/-- Every member of cuspidal inducing data has positive degree. -/
theorem CuspidalData.degree_pos_of_mem_classes (D : CuspidalData F k n)
    {χ : GeneralLinearIrreducible F k} (hχ : χ ∈ D.classes) : 0 < χ.1 := by
  rw [D.classes_eq_raw, familyMultiset, Multiset.mem_map] at hχ
  obtain ⟨i, _, rfl⟩ := hχ
  exact D.positive i

/-- Cuspidal support depends only on the representation's isomorphism class. -/
theorem cuspidalSupport_equiv {ρ : Representation k (GeneralLinear n F) V}
    {σ : Representation k (GeneralLinear n F) W}
    [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ] (e : ρ.Equiv σ) :
    cuspidalSupport ρ = cuspidalSupport σ := by
  obtain ⟨D, hD⟩ := exists_cuspidal_inducing_data σ
  rw [cuspidalSupport_eq σ D hD,
    cuspidalSupport_eq ρ D ((IsSubrepresentation.of_equiv e).trans hD)]

/-- Degree transport does not change the support's degree-labelled classes. -/
theorem cuspidalSupport_degree_transport {m n : ℕ} (h : m = n)
    (ρ : Representation k (GeneralLinear n F) V) [Representation.IsIrreducible ρ]
    [Representation.IsIrreducible (ρ.comp (generalLinearCongr h).toMonoidHom)] :
    cuspidalSupport (ρ.comp (generalLinearCongr h).toMonoidHom) = cuspidalSupport ρ := by
  subst n
  rfl

/-- The total degree of the support equals the degree of the irreducible. -/
theorem cuspidalSupport_degree_sum (ρ : Representation k (GeneralLinear n F) V)
    [Representation.IsIrreducible ρ] : (cuspidalSupport ρ |>.map Sigma.fst).sum = n := by
  obtain ⟨D, hD⟩ := exists_cuspidal_inducing_data ρ
  rw [cuspidalSupport_eq ρ D hD]
  exact D.classes_degree_sum

/-- Only positive-degree cuspidal classes occur in support. -/
theorem degree_pos_of_mem_cuspidalSupport (ρ : Representation k (GeneralLinear n F) V)
    [Representation.IsIrreducible ρ] {χ : GeneralLinearIrreducible F k}
    (hχ : χ ∈ cuspidalSupport ρ) : 0 < χ.1 := by
  obtain ⟨D, hD⟩ := exists_cuspidal_inducing_data ρ
  rw [cuspidalSupport_eq ρ D hD] at hχ
  exact D.degree_pos_of_mem_classes hχ

/-- The degree-zero irreducible has empty cuspidal support. -/
theorem cuspidalSupport_degree_zero (ρ : Representation k (GeneralLinear 0 F) V)
    [Representation.IsIrreducible ρ] : cuspidalSupport ρ = 0 := by
  rw [cuspidalSupport_eq ρ CuspidalData.empty (CuspidalData.empty_supports ρ),
    CuspidalData.classes_eq_raw, familyMultiset_eq_sum]
  exact Finset.sum_eq_zero (fun i _ => Fin.elim0 i)

/-- An irreducible has empty support exactly in degree zero. -/
theorem cuspidalSupport_eq_zero_iff (ρ : Representation k (GeneralLinear n F) V)
    [Representation.IsIrreducible ρ] : cuspidalSupport ρ = 0 ↔ n = 0 := by
  constructor
  · intro h
    have := cuspidalSupport_degree_sum ρ
    simpa only [h, Multiset.map_zero, Multiset.sum_zero, eq_comm] using this
  · intro h
    subst n
    exact cuspidalSupport_degree_zero ρ

end FiniteGeneralLinear
