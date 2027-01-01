module

public import FiniteGeneralLinear.ParabolicInduction.Support.DeterminantTwist
public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterSpaces
public import FiniteGeneralLinear.FiniteGroup.Induction.TensorCharacterInduction
public import FiniteGeneralLinear.FiniteGroup.Constituents.SubrepresentationFunctors

/-!
# Determinant characters inside parabolic induction

The determinant character of a general linear group restricts to the product
of the determinant characters of the Levi blocks. It therefore embeds into
the corresponding parabolic induction over any coefficient field. For
one-dimensional blocks this is the inducing data used to detect the rank-one
character in the cuspidal-support argument.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F k : Type*} [Field F] [Field k] {n : ℕ}
  (D : BlockDecomposition n) (α : Fˣ →* kˣ)

/-- The product of the determinant characters of all Levi blocks. -/
def uniformDeterminantLeviCharacter : D.Levi (F := F) →* kˣ :=
  piCharacter (fun i => determinantCharacter α (D.size i))

/-- The determinant character embeds into induction of its Levi restriction. -/
def determinantLeviInductionMap :
    (characterRepresentation (determinantCharacter α n)).IntertwiningMap
      (D.induction (characterRepresentation (uniformDeterminantLeviCharacter D α))) where
  toLinearMap :=
    { toFun a := ⟨fun g => (determinantCharacter α n g : k) * a, by
        intro p g
        have he := D.determinantCharacter_projection α
        have hp := DFunLike.congr_fun he p
        change determinantCharacter α n p.val =
          uniformDeterminantLeviCharacter D α (D.projection p) at hp
        change (determinantCharacter α n (p.val * g) : k) * a =
          (uniformDeterminantLeviCharacter D α (D.projection p) : k) *
            ((determinantCharacter α n g : k) * a)
        rw [map_mul, Units.val_mul, hp, mul_assoc]⟩
      map_add' a b := by
        apply Subtype.ext
        funext g
        exact mul_add _ _ _
      map_smul' c a := by
        apply Subtype.ext
        funext g
        change (determinantCharacter α n g : k) * (c * a) =
          c * ((determinantCharacter α n g : k) * a)
        ring }
  isIntertwining' g := by
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext h
    change (determinantCharacter α n h : k) * ((determinantCharacter α n g : k) * a) =
      (determinantCharacter α n (h * g) : k) * a
    rw [map_mul, Units.val_mul, mul_assoc]

/-- The embedding is injective: evaluation at the identity recovers the
original scalar. -/
theorem determinantLeviInductionMap_injective :
    Function.Injective (determinantLeviInductionMap D α) := by
  intro a b h
  have he := congrArg (fun f : InducedSpace D.parabolic
    ((characterRepresentation (uniformDeterminantLeviCharacter D α)).comp D.projection) =>
      f.val 1) h
  simpa [determinantLeviInductionMap] using he

/-- The determinant representation is a subrepresentation of the induction
of its Levi determinant characters in arbitrary characteristic. -/
theorem determinant_isSubrepresentation_levi_induction :
    IsSubrepresentation (characterRepresentation (determinantCharacter α n))
      (D.induction (characterRepresentation (uniformDeterminantLeviCharacter D α))) :=
  ⟨determinantLeviInductionMap D α, determinantLeviInductionMap_injective D α⟩

/-- The determinant representation embeds in the parabolic product of the
determinant characters on the individual blocks. -/
theorem determinant_isSubrepresentation_tensor_induction :
    IsSubrepresentation (V := k)
      (W := InducedSpace (k := k) (V := PiTensorProduct k (fun _ : Fin D.length => k))
        D.parabolic ((externalTensorFamily (fun i =>
          characterRepresentation (determinantCharacter α (D.size i)))).comp D.projection))
      (characterRepresentation (determinantCharacter α n))
      (D.induction (externalTensorFamily (fun i =>
        characterRepresentation (determinantCharacter α (D.size i))))) := by
  let e := characterTensorFamilyEquiv (fun i => determinantCharacter α (D.size i))
  let eP := representationCompEquiv D.projection e
  let eI := coindEquiv D.parabolic.subtype eP
  exact (determinant_isSubrepresentation_levi_induction D α).trans
    (IsSubrepresentation.of_equiv eI.symm)

end FiniteGeneralLinear
