module

public import FiniteGeneralLinear.ParabolicInduction.InducingData.IrreducibleDataPowers
public import FiniteGeneralLinear.ParabolicInduction.CuspidalData.CuspidalPowerData

/-! # Replacing a homogeneous factor by its actual cuspidal power

This is the first reduction in Carmon's Lemma 5.4. Homogeneity and
the
total degree determine the exact number of cuspidal copies. Uniqueness
of cuspidal support then embeds the factor into that power.

## References

- Carmon2023, Theorem 3.18, Proposition 3.22, Definition 3.23 and
Corollaries 3.25–3.27 (cuspidal
  supports and homogeneous factorization); Math738Lectures, Chapter 4, section on cuspidal
  representations.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F K : Type*} [Field F] [Field K] {k : ℕ}
  (χ : IrreducibleCharacter K (GeneralLinear k F)) (hk : 0 < k)

/-- Power data for a cuspidal irreducible agrees with the data obtained from its cuspidal class. -/
theorem IrreducibleInducingData.power_eq_ofCuspidal
    (hc : IsCuspidal χ.representation) (c : ℕ) :
    IrreducibleInducingData.power χ hk c =
      IrreducibleInducingData.ofCuspidal
        (CuspidalData.power (⟨k, χ⟩ : GeneralLinearIrreducible F K) hk hc c) := rfl

variable [Finite F] [CharZero K] [IsAlgClosed K]
  {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- The support cardinality is the number of copies in the homogeneous degree. -/
theorem IsHomogeneous.degree_eq_card_mul {n : ℕ}
    (ρ : Representation K (GeneralLinear n F) V) [Representation.IsIrreducible ρ]
    (h : IsHomogeneous (⟨k, χ⟩ : GeneralLinearIrreducible F K) ρ) :
    n = (cuspidalSupport ρ).card * k := by
  have hr := Multiset.eq_replicate_card.mpr h
  have hd := cuspidalSupport_degree_sum ρ
  rw [hr, Multiset.map_replicate, Multiset.sum_replicate] at hd
  exact hd.symm

include hk in
/-- Degree fixes the cardinality of a homogeneous cuspidal support. -/
theorem IsHomogeneous.support_eq_replicate {c : ℕ}
    (ρ : Representation K (GeneralLinear (c * k) F) V) [Representation.IsIrreducible ρ]
    (h : IsHomogeneous (⟨k, χ⟩ : GeneralLinearIrreducible F K) ρ) :
    cuspidalSupport ρ = Multiset.replicate c (⟨k, χ⟩ : GeneralLinearIrreducible F K) := by
  have hr := Multiset.eq_replicate_card.mpr h
  have hd := cuspidalSupport_degree_sum ρ
  rw [hr, Multiset.map_replicate, Multiset.sum_replicate] at hd
  change (cuspidalSupport ρ).card * k = c * k at hd
  have hcard : (cuspidalSupport ρ).card = c := mul_right_cancel₀ (Nat.ne_of_gt hk) hd
  exact hr.trans (congrArg (fun m => Multiset.replicate m
    (⟨k, χ⟩ : GeneralLinearIrreducible F K)) hcard)

/-- The replacement uses a proved embedding into the actual induced-function power. -/
theorem IsHomogeneous.embedding_power (hc : IsCuspidal χ.representation) {c : ℕ}
    (ρ : Representation K (GeneralLinear (c * k) F) V) [Representation.IsIrreducible ρ]
    (h : IsHomogeneous (⟨k, χ⟩ : GeneralLinearIrreducible F K) ρ) :
    IsSubrepresentation ρ (IrreducibleInducingData.power χ hk c).inducedRep.ρ := by
  obtain ⟨D, hD⟩ := exists_cuspidal_inducing_data ρ
  let E := CuspidalData.power (⟨k, χ⟩ : GeneralLinearIrreducible F K) hk hc c
  have he : D.classes = E.classes :=
    (cuspidalSupport_eq ρ D hD).symm.trans
      ((IsHomogeneous.support_eq_replicate χ hk ρ h).trans
        (CuspidalData.classes_power _ hk hc c).symm)
  exact hD.trans (IsSubrepresentation.of_equiv (D.equivOfClassesEq E he))

end FiniteGeneralLinear
