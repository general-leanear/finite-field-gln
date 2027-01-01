module

public import FiniteGeneralLinear.ParabolicInduction.Support.SupportPartitions

/-!
# Irreducibles with distinct cuspidal factors

## References

- Carmon2023, Theorem 3.18, Proposition 3.22, Definition 3.23 and
Corollaries 3.25–3.27 (cuspidal
  supports and homogeneous factorization); Math738Lectures, Chapter 4, section on cuspidal
  representations.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F k : Type*} [Field F] [Finite F] [Field k] [CharZero k] [IsAlgClosed k]

/-- Distinct cuspidal factors induce an irreducible representation in any coordinates. -/
theorem CuspidalData.irreducible_of_nodup {n : ℕ} (D : CuspidalData F k n)
    (hD : D.classes.Nodup) : Representation.IsIrreducible (V := D.Space) D.induced := by
  apply (irreducible_equiv_iff (V := D.Space)
    (W := ParabolicInductionSpace D.composition (externalTensorFamily D.normalizedFactors))
    D.normalizedEquiv).mpr
  apply (cuspidal_product_irreducible_iff D.normalizedFactors D.normalized_cuspidal).mpr
  intro i j hij
  change (Finset.univ.val.map (fun i =>
    generalLinearIrreducibleClass (D.normalizedFactors i))).Nodup at hD
  exact Multiset.inj_on_of_nodup_map hD i (Finset.mem_univ_val i)
    j (Finset.mem_univ_val j) hij

/-- A cuspidal support without repeated factors determines the irreducible representation. -/
theorem class_eq_of_nodup_support {n m : ℕ} {V W : Type*}
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup W] [Module k W] [Module.Finite k W]
    (π : Representation k (GeneralLinear n F) V)
    (σ : Representation k (GeneralLinear m F) W)
    [Representation.IsIrreducible π] [Representation.IsIrreducible σ]
    (he : cuspidalSupport π = cuspidalSupport σ) (hn : (cuspidalSupport π).Nodup) :
    generalLinearIrreducibleClass π = generalLinearIrreducibleClass σ := by
  have hnm : n = m := by
    rw [← cuspidalSupport_degree_sum π, ← cuspidalSupport_degree_sum σ, he]
  subst m
  obtain ⟨D, hD⟩ := exists_cuspidal_inducing_data π
  obtain ⟨E, hE⟩ := exists_cuspidal_inducing_data σ
  have hc : D.classes = E.classes :=
    (cuspidalSupport_eq π D hD).symm.trans (he.trans (cuspidalSupport_eq σ E hE))
  have := D.irreducible_of_nodup ((cuspidalSupport_eq π D hD) ▸ hn)
  have hσ := IsSubrepresentation.trans (U := W) (V := E.Space) (W := D.Space) hE
    (IsSubrepresentation.of_equiv (V := E.Space) (W := D.Space) (E.equivOfClassesEq D hc.symm))
  obtain ⟨eπ⟩ := hD.nonempty_equiv
  obtain ⟨eσ⟩ := hσ.nonempty_equiv
  exact (generalLinearIrreducibleClass_eq_iff π σ).mpr ⟨rfl, ⟨eπ.trans eσ.symm⟩⟩

end FiniteGeneralLinear
