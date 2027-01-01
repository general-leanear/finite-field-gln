module

public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterSpaces

/-! # Character functionals as vectors in the contragredient

A functional transforming by `χ` is exactly a vector transforming by
`χ⁻¹` in the dual representation. The equivalence keeps the original
linear functional, which permits explicit root averages on functionals.

## References

- Related character duality: Carmon2023, §2.1, Definition 2.1
(character-isotypic Jacquet space)
  and Theorem 2.5 (Frobenius reciprocity); Math738Lectures, Chapter 2, “Harmonic analysis for
  finite groups.”
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (ρ : Representation K G V) (H : Subgroup G) (χ : Character K H)

/-- A character functional is an eigenvector in the dual representation for the inverse
character. -/
theorem functional_mem_dual_characterSpace
    (ℓ : Representation.IntertwiningMap (ρ.comp H.subtype) (characterRepresentation χ)) :
    ℓ.toLinearMap ∈ characterSpace (ρ.dual.comp H.subtype) χ⁻¹ := by
  apply (mem_characterSpace _ _ _).mpr
  intro h
  apply LinearMap.ext
  intro v
  change ℓ (ρ h.val⁻¹ v) = (χ⁻¹ h : K) * ℓ v
  have he := Representation.IntertwiningMap.isIntertwining _ _ ℓ h⁻¹ v
  change ℓ (ρ h.val⁻¹ v) = (χ h⁻¹ : K) * ℓ v at he
  simpa only [map_inv, MonoidHom.inv_apply, Units.val_inv_eq_inv_val] using he

/-- Turn an inverse-character eigenvector in the dual representation into an equivariant character
functional. -/
def dualCharacterVectorToFunctional (φ : characterSpace (ρ.dual.comp H.subtype) χ⁻¹) :
    Representation.IntertwiningMap (ρ.comp H.subtype) (characterRepresentation χ) where
  toLinearMap := φ.val
  isIntertwining' h := by
    apply LinearMap.ext
    intro v
    change φ.val (ρ h.val v) = (χ h : K) * φ.val v
    have he := congrArg (fun L : Module.Dual K V => L v)
      ((mem_characterSpace _ _ _).mp φ.property h⁻¹)
    change φ.val (ρ (h⁻¹).val⁻¹ v) = (χ⁻¹ h⁻¹ : K) * φ.val v at he
    simpa only [Subgroup.coe_inv, inv_inv, MonoidHom.inv_apply, map_inv] using he

/-- Identify character functionals with inverse-character eigenvectors in the dual
representation. -/
def characterFunctionalDualEquiv :
    Representation.IntertwiningMap (ρ.comp H.subtype) (characterRepresentation χ) ≃ₗ[K]
      characterSpace (ρ.dual.comp H.subtype) χ⁻¹ where
  toFun ℓ := ⟨ℓ.toLinearMap, functional_mem_dual_characterSpace ρ H χ ℓ⟩
  invFun := dualCharacterVectorToFunctional ρ H χ
  left_inv ℓ := by apply Representation.IntertwiningMap.ext; rfl
  right_inv φ := by apply Subtype.ext; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end FiniteGeneralLinear
