module

public import FiniteGeneralLinear.ParabolicInduction.Support.CuspidalSupportDegree
public import FiniteGeneralLinear.ParabolicInduction.CuspidalData.CuspidalReordering

/-!
# Cuspidal classes and repeated cuspidal inducing data

## References

- Carmon2023, §5.1, branching tables (5.1)–(5.2), and Lemmas 5.2–5.4
(cuspidal Speh and Steinberg
  induction).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F k : Type*} [Field F] [Finite F] [Field k] [CharZero k] [IsAlgClosed k]

/-- Every class in cuspidal inducing data is cuspidal. -/
theorem CuspidalData.isCuspidal_of_mem_classes {n : ℕ} (D : CuspidalData F k n)
    {χ : GeneralLinearIrreducible F k} (hχ : χ ∈ D.classes) : IsCuspidal χ.2.representation := by
  rw [D.classes_eq_raw, familyMultiset, Multiset.mem_map] at hχ
  obtain ⟨i, _, rfl⟩ := hχ
  exact D.cuspidal i

/-- The chosen representative of every cuspidal-support class is cuspidal. -/
theorem isCuspidal_of_mem_cuspidalSupport {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    (ρ : Representation k (GeneralLinear n F) V) [Representation.IsIrreducible ρ]
    {χ : GeneralLinearIrreducible F k} (hχ : χ ∈ cuspidalSupport ρ) :
    IsCuspidal χ.2.representation := by
  obtain ⟨D, hD⟩ := exists_cuspidal_inducing_data ρ
  rw [cuspidalSupport_eq ρ D hD] at hχ
  exact D.isCuspidal_of_mem_classes hχ

/-- Repeated copies of a positive-degree cuspidal class. -/
def CuspidalData.power (χ : GeneralLinearIrreducible F k) (hpos : 0 < χ.1)
    (hc : IsCuspidal χ.2.representation) (m : ℕ) : CuspidalData F k (m * χ.1) where
  blocks :=
    { length := m
      size _ := χ.1
      coordinates := Fintype.equivFinOfCardEq (by simp) }
  positive _ := hpos
  characters _ := χ.2
  cuspidal _ := hc

/-- The cuspidal data for a power has the original degree-labelled class repeated by the power. -/
@[simp]
theorem CuspidalData.classes_power (χ : GeneralLinearIrreducible F k) (hpos : 0 < χ.1)
    (hc : IsCuspidal χ.2.representation) (m : ℕ) :
    (CuspidalData.power χ hpos hc m).classes = Multiset.replicate m χ := by
  rw [CuspidalData.classes_eq_raw]
  change familyMultiset (fun _ : Fin m => χ) = _
  simp [familyMultiset]

end FiniteGeneralLinear
