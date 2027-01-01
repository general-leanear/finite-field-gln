module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.BlockDeterminant
public import FiniteGeneralLinear.ParabolicInduction.Support.BlockSupportProduct
public import FiniteGeneralLinear.ParabolicInduction.Support.CuspidalSupportSingleton
public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.TwistFunctors

/-!
# Determinant twists and cuspidal support

## References

- Carmon2023, Theorem 3.18, Proposition 3.22, Definition 3.23 and
Corollaries 3.25–3.27 (cuspidal
  supports and homogeneous factorization); Math738Lectures, Chapter 4, section on cuspidal
  representations.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F k : Type*} [Field F] [Field k]

/-- Extend a multiplicative field character to `GLₙ` using determinant. -/
def determinantCharacter (α : Fˣ →* kˣ) (n : ℕ) : GeneralLinear n F →* kˣ :=
  α.comp Matrix.GeneralLinearGroup.det

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module k V]

/-- The determinant twist of a general linear group representation. -/
abbrev determinantTwist (π : Representation k (GeneralLinear n F) V) (α : Fˣ →* kˣ) :=
  characterTwist π (determinantCharacter α n)

@[simp]
theorem determinantCharacter_one : determinantCharacter (1 : Fˣ →* kˣ) n = 1 := rfl

theorem determinantCharacter_mul (α β : Fˣ →* kˣ) :
    determinantCharacter (α * β) n = determinantCharacter α n * determinantCharacter β n := rfl

@[simp]
theorem determinantTwist_one (π : Representation k (GeneralLinear n F) V) :
    determinantTwist π 1 = π := characterTwist_one π

theorem determinantTwist_twice (π : Representation k (GeneralLinear n F) V) (α β : Fˣ →* kˣ) :
    determinantTwist (determinantTwist π α) β = determinantTwist π (β * α) :=
  characterTwist_twice π _ _

/-- Determinant twists preserve cuspidality because unipotents have determinant one. -/
theorem IsCuspidal.determinantTwist {π : Representation k (GeneralLinear n F) V}
    (hπ : IsCuspidal π) (α : Fˣ →* kˣ) : IsCuspidal (determinantTwist π α) := by
  rw [isCuspidal_iff_no_fixed_vectors] at hπ ⊢
  intro μ hμ v hv
  apply hπ μ hμ v
  intro u
  simpa [determinantCharacter, determinant_unipotent μ u] using hv u

namespace BlockDecomposition

variable (D : BlockDecomposition n)

theorem determinantCharacter_projection (α : Fˣ →* kˣ) :
    (determinantCharacter α n).comp D.parabolic.subtype =
      (piCharacter (fun i => determinantCharacter α (D.size i))).comp D.projection := by
  apply MonoidHom.ext
  intro p
  change α (Matrix.GeneralLinearGroup.det p.val) =
    ∏ i, α (Matrix.GeneralLinearGroup.det (D.projection p i))
  rw [D.determinant_projection, map_prod]

/-- Twisting commutes with parabolic products. -/
def determinantTwistInductionEquiv {W : Fin D.length → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    (π : ∀ i, Representation k (GeneralLinear (D.size i) F) (W i)) (α : Fˣ →* kˣ) :
    (determinantTwist (D.induction (externalTensorFamily π)) α).Equiv
      (D.induction (externalTensorFamily (fun i => determinantTwist (π i) α))) := by
  have he : characterTwist ((externalTensorFamily π).comp D.projection)
      ((determinantCharacter α n).comp D.parabolic.subtype) =
      (externalTensorFamily (fun i => determinantTwist (π i) α)).comp D.projection := by
    rw [D.determinantCharacter_projection, ← characterTwist_comp, characterTwist_tensorFamily]
  have e := coindTwistEquiv D.parabolic.subtype ((externalTensorFamily π).comp D.projection)
    (determinantCharacter α n)
  rw [he] at e
  exact e

end BlockDecomposition

variable [Module.Finite k V]

/-- Determinant twisting as a map on irreducible isomorphism classes of all degrees. -/
def determinantTwistClass (α : Fˣ →* kˣ) (c : GeneralLinearIrreducible F k) :
    GeneralLinearIrreducible F k := generalLinearIrreducibleClass
      (determinantTwist c.2.representation α)

theorem determinantTwistClass_of_representation (π : Representation k (GeneralLinear n F) V)
    [Representation.IsIrreducible π] (α : Fˣ →* kˣ) :
    determinantTwistClass α (generalLinearIrreducibleClass π) =
      generalLinearIrreducibleClass (determinantTwist π α) := by
  apply congrArg (Sigma.mk n)
  apply Subtype.ext
  change (determinantTwist (IrreducibleCharacter.ofRepresentation π).representation α).character =
    (determinantTwist π α).character
  funext g
  erw [characterTwist_character, characterTwist_character,
    IrreducibleCharacter.representation_character]
  rfl

@[simp]
theorem determinantTwistClass_one (c : GeneralLinearIrreducible F k) :
    determinantTwistClass 1 c = c := by
  obtain ⟨n, χ⟩ := c
  apply congrArg (Sigma.mk n)
  apply Subtype.ext
  change Representation.character (determinantTwist χ.representation 1) = χ.val
  rw [determinantTwist_one]
  exact IrreducibleCharacter.representation_character χ

theorem determinantTwistClass_twice (α β : Fˣ →* kˣ) (c : GeneralLinearIrreducible F k) :
    determinantTwistClass β (determinantTwistClass α c) = determinantTwistClass (β * α) c := by
  change determinantTwistClass β (generalLinearIrreducibleClass
    (determinantTwist c.2.representation α)) = _
  rw [determinantTwistClass_of_representation]
  apply congrArg (Sigma.mk c.1)
  apply Subtype.ext
  change Representation.character (determinantTwist (determinantTwist c.2.representation α) β) =
    Representation.character (determinantTwist c.2.representation (β * α))
  rw [determinantTwist_twice]

/-- Twisting permutes irreducible isomorphism classes, preserving their degrees. -/
def determinantTwistClassEquiv (α : Fˣ →* kˣ) :
    GeneralLinearIrreducible F k ≃ GeneralLinearIrreducible F k where
  toFun := determinantTwistClass α
  invFun := determinantTwistClass α⁻¹
  left_inv c := by
    rw [determinantTwistClass_twice, inv_mul_cancel α, determinantTwistClass_one]
  right_inv c := by
    rw [determinantTwistClass_twice, mul_inv_cancel α, determinantTwistClass_one]

variable [Finite F] [CharZero k] [IsAlgClosed k]

/-- Cuspidal support is twisted factor by factor. -/
theorem cuspidalSupport_determinantTwist (π : Representation k (GeneralLinear n F) V)
    [Representation.IsIrreducible π] (α : Fˣ →* kˣ) :
    cuspidalSupport (determinantTwist π α) =
      (cuspidalSupport π).map (determinantTwistClass α) := by
  classical
  obtain ⟨D, hD⟩ := exists_cuspidal_inducing_data π
  let M := InducedSpace D.blocks.parabolic
    ((externalTensorFamily (fun i => determinantTwist (D.factors i) α)).comp D.blocks.projection)
  have hsub := IsSubrepresentation.trans (U := V) (V := D.Space) (W := M)
    (hD.characterTwist (determinantCharacter α n))
    (IsSubrepresentation.of_equiv (V := D.Space) (W := M)
      (D.blocks.determinantTwistInductionEquiv D.factors α))
  have hm : (familyMultiset (fun i => ⟨D.blocks.size i, D.characters i⟩)).map
      (determinantTwistClass α) = familyMultiset (fun i =>
        determinantTwistClass α ⟨D.blocks.size i, D.characters i⟩) := by
    simp [familyMultiset, Function.comp_def]
  rw [D.blocks.cuspidalSupport_of_constituent (fun i => determinantTwist (D.factors i) α)
    (determinantTwist π α) hsub, cuspidalSupport_eq π D hD, D.classes_eq_raw, hm,
    familyMultiset_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [cuspidalSupport_of_isCuspidal _ (D.positive i) ((D.cuspidal i).determinantTwist α)]
  rfl

end FiniteGeneralLinear
