module

public import FiniteGeneralLinear.ParabolicInduction.Support.CuspidalSupportDegree
public import FiniteGeneralLinear.FiniteGroup.Representations.ScalarRepresentations

/-!
# Singleton cuspidal supports and the trivial rank-one class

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
  {n : ℕ} {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- A positive-degree cuspidal irreducible has its own singleton as cuspidal support. -/
theorem cuspidalSupport_of_isCuspidal (ρ : Representation k (GeneralLinear n F) V)
    [Representation.IsIrreducible ρ] (hn : 0 < n) (hρ : IsCuspidal ρ) :
    cuspidalSupport ρ = {generalLinearIrreducibleClass ρ} := by
  let χ := IrreducibleCharacter.ofRepresentation ρ
  obtain ⟨e⟩ := (irreducible_equiv_iff_character_eq ρ χ.representation).mpr (by
    rw [IrreducibleCharacter.representation_character]; rfl)
  let D := CuspidalData.single hn χ (hρ.of_equiv e)
  have hs : D.Supports ρ := by
    apply IsSubrepresentation.of_equiv (V := V) (W := D.Space)
    apply Classical.choice
    apply (representation_equiv_iff_character_eq (V := V) (W := D.Space) ρ D.induced).mpr
    erw [CuspidalData.single_character]
    rfl
  rw [cuspidalSupport_eq ρ D hs, CuspidalData.classes_eq_raw, familyMultiset_eq_sum]
  change (∑ _ : Fin 1, ({⟨n, χ⟩} : Multiset (GeneralLinearIrreducible F k))) = _
  simp [χ, generalLinearIrreducibleClass]

/-- The cuspidal isomorphism class excluded by Godement--Jacquet multiplicity one. -/
def trivialRankOneClass : GeneralLinearIrreducible F k := ⟨1, trivialIrreducibleCharacter⟩

/-- The trivial representation of GL₁ has its own class as its singleton cuspidal support. -/
@[simp]
theorem cuspidalSupport_trivial_rank_one :
    cuspidalSupport (Representation.trivial k (GeneralLinear 1 F) k) =
      {trivialRankOneClass (F := F) (k := k)} :=
  cuspidalSupport_of_isCuspidal _ (by decide) (isCuspidal_degree_one _)

end FiniteGeneralLinear
