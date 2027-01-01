module

public import FiniteGeneralLinear.Modular.CuspidalData.ModularCuspidalDuality
public import FiniteGeneralLinear.Modular.Determinant.ModularDeterminantFactor
public import FiniteGeneralLinear.FiniteGroup.Duality.DualEquivalences
public import FiniteGeneralLinear.FiniteGroup.Duality.DoubleDual

/-!
# Rank-one cuspidal labels under contragredience

Dualizing the specified inducing factors inverts their rank-one character
labels. The proof extracts an actual factor equivalence, dualizes it using
the evaluation pairing, and returns to the original labeled data. It uses
neither ordinary characters nor semisimplicity.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.ModularCuspidalData

variable {F k : Type*} [Field F] [Finite F] [Field k] {n : ℕ}
  (D : ModularCuspidalData F k n) (hq : (Nat.card F : k) ≠ 0) (α : Fˣ →* kˣ)

/-- A rank-one label in the dual cuspidal data is the inverse of a label
in the original data, with the same original block retained. -/
theorem rankOne_mem_of_dual
    (h : modularRankOneCharacterClass α ∈ (D.dual hq).classes) :
    modularRankOneCharacterClass α⁻¹ ∈ D.classes := by
  obtain ⟨i, _, ⟨e⟩⟩ := (D.dual hq).exists_factor_equiv_determinant_of_rankOne_mem α h
  let f := (D.dualFactorEquiv hq i).trans e
  let g := (doubleDualEquiv (D.factor i)).symm.trans
    ((representationDualEquiv f).symm.trans
      (characterRepresentationDualEquiv (determinantCharacter α (D.blocks.size i))))
  exact D.rankOne_mem_of_factor_equiv_determinant α⁻¹ i g

/-- Every original rank-one label gives the inverse label in the dual
cuspidal data. -/
theorem rankOne_dual_mem_of_mem
    (h : modularRankOneCharacterClass α ∈ D.classes) :
    modularRankOneCharacterClass α⁻¹ ∈ (D.dual hq).classes := by
  obtain ⟨i, _, ⟨e⟩⟩ := D.exists_factor_equiv_determinant_of_rankOne_mem α h
  let f := (D.dualFactorEquiv hq i).symm.trans
    ((representationDualEquiv e).symm.trans
      (characterRepresentationDualEquiv (determinantCharacter α (D.blocks.size i))))
  exact (D.dual hq).rankOne_mem_of_factor_equiv_determinant α⁻¹ i f

/-- Contragredience inverts exactly the rank-one labels of the specified
cuspidal embedding data. -/
theorem rankOne_mem_dual_iff :
    modularRankOneCharacterClass α ∈ (D.dual hq).classes ↔
      modularRankOneCharacterClass α⁻¹ ∈ D.classes := by
  constructor
  · exact D.rankOne_mem_of_dual hq α
  · intro h
    have he : (α⁻¹)⁻¹ = α := by ext x; simp
    have hm := D.rankOne_dual_mem_of_mem hq α⁻¹ h
    rw [he] at hm
    exact hm

end FiniteGeneralLinear.ModularCuspidalData
