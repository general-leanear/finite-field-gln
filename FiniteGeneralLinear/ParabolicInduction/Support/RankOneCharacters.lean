module

public import FiniteGeneralLinear.ParabolicInduction.Support.DeterminantTwist

/-!
# Multiplicative characters as rank-one cuspidal representations

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F k : Type*} [Field F] [Field k]

/-- The one-dimensional representation of `GL₁` attached to a field character. -/
abbrev rankOneRepresentation (α : Fˣ →* kˣ) :=
  determinantTwist (Representation.trivial k (GeneralLinear 1 F) k) α

theorem rankOneRepresentation_apply (α : Fˣ →* kˣ) (g : GeneralLinear 1 F) (v : k) :
    rankOneRepresentation α g v = (α (Matrix.GeneralLinearGroup.det g) : k) * v := rfl

/-- The irreducible class of a multiplicative character, regarded as a `GL₁` representation. -/
def rankOneCharacterClass (α : Fˣ →* kˣ) : GeneralLinearIrreducible F k :=
  determinantTwistClass α trivialRankOneClass

@[simp]
theorem rankOneCharacterClass_degree (α : Fˣ →* kˣ) :
    (rankOneCharacterClass α).1 = 1 := rfl

@[simp]
theorem determinantTwistClass_inv_rankOne (α : Fˣ →* kˣ) :
    determinantTwistClass α⁻¹ (rankOneCharacterClass α) = trivialRankOneClass := by
  rw [rankOneCharacterClass, determinantTwistClass_twice, inv_mul_cancel α,
    determinantTwistClass_one]

/-- The class label agrees with the concrete scalar representation. -/
theorem rankOneRepresentation_class (α : Fˣ →* kˣ) :
    generalLinearIrreducibleClass (rankOneRepresentation α) = rankOneCharacterClass α :=
  (determinantTwistClass_of_representation
    (Representation.trivial k (GeneralLinear 1 F) k) α).symm

@[simp]
theorem rankOneCharacterClass_character (α : Fˣ →* kˣ) (g : GeneralLinear 1 F) :
    (rankOneCharacterClass α).2.val g = (α (Matrix.GeneralLinearGroup.det g) : k) := by
  change Representation.character (determinantTwist
    (trivialIrreducibleCharacter (k := k) (G := GeneralLinear 1 F)).representation α) g = _
  rw [characterTwist_character, IrreducibleCharacter.representation_character,
    trivialIrreducibleCharacter_val, mul_one]
  rfl

/-- Distinct multiplicative characters give distinct irreducible classes. -/
theorem rankOneCharacterClass_injective :
    Function.Injective (rankOneCharacterClass (F := F) (k := k)) := by
  intro α β h
  have hχ : (rankOneCharacterClass α).2 = (rankOneCharacterClass β).2 :=
    eq_of_heq (Sigma.mk.inj h).2
  apply MonoidHom.ext
  intro u
  apply Units.ext
  obtain ⟨g, rfl⟩ := Matrix.GeneralLinearGroup.det_surjective (n := Fin 1) u
  have he := congrArg (fun χ : IrreducibleCharacter k (GeneralLinear 1 F) => χ.val g) hχ
  simpa only [rankOneCharacterClass_character] using he

variable [Finite F] [CharZero k] [IsAlgClosed k]

@[simp]
theorem cuspidalSupport_rankOneRepresentation (α : Fˣ →* kˣ) :
    cuspidalSupport (rankOneRepresentation α) = {rankOneCharacterClass α} := by
  rw [cuspidalSupport_of_isCuspidal _ (by decide) (isCuspidal_degree_one _),
    rankOneRepresentation_class]

/-- The same support statement with a degree equality, for use in block induction. -/
theorem cuspidalSupport_rankOne_twist {d : ℕ} (hd : d = 1) (α : Fˣ →* kˣ) :
    cuspidalSupport (determinantTwist (Representation.trivial k (GeneralLinear d F) k) α) =
      {rankOneCharacterClass α} := by
  subst d
  exact cuspidalSupport_rankOneRepresentation α

/-- The function space for induction of scalar determinant characters. -/
abbrev CharacterInductionSpace {n : ℕ} (D : BlockDecomposition n)
    (α : Fin D.length → Fˣ →* kˣ) :=
  InducedSpace (k := k) (V := PiTensorProduct k (fun _ : Fin D.length => k)) D.parabolic
    ((externalTensorFamily (fun i =>
      determinantTwist (Representation.trivial k (GeneralLinear (D.size i) F) k) (α i))).comp
      D.projection)

/-- Parabolic induction of scalar determinant characters; for blocks of size one,
this is the usual principal-series induction. -/
abbrev characterInduction {n : ℕ} (D : BlockDecomposition n)
    (α : Fin D.length → Fˣ →* kˣ) :
    Representation k (GeneralLinear n F) (CharacterInductionSpace D α) :=
  D.induction (externalTensorFamily (fun i =>
    determinantTwist (Representation.trivial k (GeneralLinear (D.size i) F) k) (α i)))

end FiniteGeneralLinear
