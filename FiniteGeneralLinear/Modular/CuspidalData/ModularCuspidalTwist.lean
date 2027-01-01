module

public import FiniteGeneralLinear.Modular.CuspidalData.ModularCuspidalDualLabels
public import FiniteGeneralLinear.ParabolicInduction.Support.DeterminantTwist

/-!
# Determinant twists of the specified modular cuspidal data

Twist each original cuspidal factor, keeping its block label. The actual
induction equivalence transports an embedding to these twisted data.
Untwisting a rank-one factor computes its original character label. After
duality this gives both the surjection and the character exclusion needed
for the second zero-form zeta multiplicity-one support contradiction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.ModularCuspidalData

variable {F k : Type*} [Field F] [Field k] {n : ℕ}
  (D : ModularCuspidalData F k n) (α : Fˣ →* kˣ)

/-- Twist the actual cuspidal factors by the determinant character,
retaining the original ordered blocks. -/
def twist : ModularCuspidalData F k n := by
  let c i := IrreducibleRepresentationClass.ofRepresentation (determinantTwist (D.factor i) α)
  refine ⟨D.blocks, D.positive, c, ?_⟩
  intro i
  obtain ⟨e⟩ := (IrreducibleRepresentationClass.ofRepresentation_eq_iff
    (determinantTwist (D.factor i) α) (c i).representation).mp
      (IrreducibleRepresentationClass.ofRepresentation_representation (c i)).symm
  exact ((D.cuspidal i).determinantTwist α).of_equiv e

/-- A chosen twisted representative is equivalent to the twist of the
original factor. -/
def twistFactorEquiv (i : Fin D.blocks.length) :
    (determinantTwist (D.factor i) α).Equiv ((D.twist α).factor i) := by
  let c := IrreducibleRepresentationClass.ofRepresentation (determinantTwist (D.factor i) α)
  change (determinantTwist (D.factor i) α).Equiv c.representation
  apply Classical.choice
  apply (IrreducibleRepresentationClass.ofRepresentation_eq_iff _ _).mp
  exact (IrreducibleRepresentationClass.ofRepresentation_representation c).symm

/-- Twisting the original cuspidal induction gives the induction of the
twisted actual factors. -/
def twistInductionEquiv : (determinantTwist D.induced α).Equiv (D.twist α).induced :=
  (D.blocks.determinantTwistInductionEquiv D.factor α).trans
    (coindEquiv D.blocks.parabolic.subtype
      (representationCompEquiv D.blocks.projection
        (externalTensorFamilyEquiv (D.twistFactorEquiv α))))

/-- The original embedding remains an embedding after determinant twisting. -/
theorem twist_embeds {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Representation k (GeneralLinear n F) V) (hρ : D.Embeds ρ) :
    (D.twist α).Embeds (determinantTwist ρ α) :=
  (hρ.characterTwist (determinantCharacter α n)).trans
    (IsSubrepresentation.of_equiv (D.twistInductionEquiv α))

/-- Untwisting a rank-one label in the twisted data gives its actual
original rank-one character. -/
theorem rankOne_mem_of_twist (β : Fˣ →* kˣ)
    (h : modularRankOneCharacterClass β ∈ (D.twist α).classes) :
    modularRankOneCharacterClass (α⁻¹ * β) ∈ D.classes := by
  obtain ⟨i, _, ⟨e⟩⟩ := (D.twist α).exists_factor_equiv_determinant_of_rankOne_mem β h
  change Fin D.blocks.length at i
  change ((D.twist α).factor i).Equiv
    (characterRepresentation (determinantCharacter β (D.blocks.size i))) at e
  let f := characterTwistEquiv ((D.twistFactorEquiv α i).trans e)
    (determinantCharacter α⁻¹ (D.blocks.size i))
  have hα : α⁻¹ * α = 1 := by ext x; simp
  have hs : determinantTwist (determinantTwist (D.factor i) α) α⁻¹ = D.factor i := by
    rw [determinantTwist_twice, hα, determinantTwist_one]
  have ht : characterTwist
      (characterRepresentation (determinantCharacter β (D.blocks.size i)))
      (determinantCharacter α⁻¹ (D.blocks.size i)) =
      characterRepresentation (determinantCharacter (α⁻¹ * β) (D.blocks.size i)) := by
    rw [characterRepresentation, characterTwist_twice]
    rfl
  change (determinantTwist (determinantTwist (D.factor i) α) α⁻¹).Equiv _ at f
  erw [hs, ht] at f
  exact D.rankOne_mem_of_factor_equiv_determinant (α⁻¹ * β) i f

variable [Finite F] (hq : (Nat.card F : k) ≠ 0)

/-- The dual of a twisted original embedding is a surjection from the
induction of the twisted dual cuspidal data. -/
theorem twist_dual_induced_surjects {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Representation k (GeneralLinear n F) V) (hρ : D.Embeds ρ) :
    ∃ T : ((D.twist α).dual hq).induced.IntertwiningMap (determinantTwist ρ α).dual,
      Function.Surjective T :=
  (D.twist α).dual_induced_surjects hq (determinantTwist ρ α) (D.twist_embeds α ρ hρ)

/-- A rank-one character forbidden in the original data stays forbidden
after the corresponding determinant twist and contragredience. -/
theorem rankOne_not_mem_twist_dual (β : Fˣ →* kˣ)
    (h : modularRankOneCharacterClass (α⁻¹ * β⁻¹) ∉ D.classes) :
    modularRankOneCharacterClass β ∉ ((D.twist α).dual hq).classes := by
  intro hm
  exact h (D.rankOne_mem_of_twist α β⁻¹ ((D.twist α).rankOne_mem_of_dual hq β hm))

end FiniteGeneralLinear.ModularCuspidalData
