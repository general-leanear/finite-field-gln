module

public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterRestriction
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.InductionTensorFamily
public import FiniteGeneralLinear.FiniteGroup.Induction.InductionProperties
public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.TwistFunctors
public import Mathlib.RingTheory.PiTensorProduct

/-! # Inducing products of one-dimensional characters

The external tensor product of character representations is their product
character, and induction respects this factorization. This gives a product
version of Frobenius reciprocity for character eigenspaces.

## References

- Carmon2023, §3.1, Propositions 3.2–3.4 (tensor products and
parabolic induction); Theorem 3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k : Type*} [Field k] {r : ℕ}
  {G H : Fin r → Type*} [∀ i, Group (G i)] [∀ i, Group (H i)]

/-- Identify the external tensor product of character representations with the product character
representation. -/
def characterTensorFamilyEquiv {I : Type*} [Fintype I] {L : I → Type*}
    [∀ i, Group (L i)] (χ : ∀ i, Character k (L i)) :
    (externalTensorFamily (fun i => characterRepresentation (χ i))).Equiv
      (characterRepresentation (piCharacter χ)) := by
  refine Representation.Equiv.mk (PiTensorProduct.constantBaseRingEquiv I k).toLinearEquiv ?_
  intro g
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro f
  change (PiTensorProduct.constantBaseRingEquiv I k)
      (PiTensorProduct.map (fun i => (characterRepresentation (χ i)) (g i))
        (PiTensorProduct.tprod k f)) =
    (piCharacter χ g : k) * (PiTensorProduct.constantBaseRingEquiv I k)
      (PiTensorProduct.tprod k f)
  rw [PiTensorProduct.map_tprod, PiTensorProduct.constantBaseRingEquiv_tprod,
    PiTensorProduct.constantBaseRingEquiv_tprod]
  simp only [characterRepresentation_apply, piCharacter, MonoidHom.coe_mk, OneHom.coe_mk,
    Units.coe_prod, Finset.prod_mul_distrib]

variable [CharZero k] [∀ i, Finite (G i)] [∀ i, Finite (H i)] [IsAlgClosed k]

/-- Identify the tensor product of coinduced characters with coinduction of their product
character. -/
def coindCharacterTensorFamilyEquiv (φ : ∀ i, H i →* G i) (χ : ∀ i, Character k (H i)) :
    (externalTensorFamily (fun i =>
      Representation.coind (φ i) (characterRepresentation (χ i)))).Equiv
      (Representation.coind (MonoidHom.piMap φ) (characterRepresentation (piCharacter χ))) :=
  (coindTensorFamilyEquiv φ (fun i => characterRepresentation (χ i))).trans
    (coindEquiv (MonoidHom.piMap φ) (characterTensorFamilyEquiv χ))

theorem finrank_characterSpace_tensorCoind_hom {V : Type*}
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    (φ : ∀ i, H i →* G i) (ρ : Representation k (∀ i, G i) V)
    (χ : ∀ i, Character k (H i)) :
    Module.finrank k (characterSpace (ρ.comp (MonoidHom.piMap φ)) (piCharacter χ)) =
      Module.finrank k (ρ.IntertwiningMap (externalTensorFamily
        (fun i => Representation.coind (φ i) (characterRepresentation (χ i))))) := by
  rw [← finrank_characterSpace_coind_hom]
  exact finrank_intertwining_character_congr_right ρ _ _
    (Representation.char_iso
      (V := PiTensorProduct k
        (fun i => Representation.coindV (φ i) (characterRepresentation (χ i))))
      (W := Representation.coindV (MonoidHom.piMap φ) (characterRepresentation (piCharacter χ)))
      (coindCharacterTensorFamilyEquiv φ χ)).symm

theorem finrank_hom_tensorCoind_eq_sum {V : Type*}
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    (φ : ∀ i, H i →* G i) (ρ : Representation k (∀ i, G i) V)
    (χ : ∀ i, Character k (H i)) :
    Module.finrank k (ρ.IntertwiningMap (externalTensorFamily
      (fun i => Representation.coind (φ i) (characterRepresentation (χ i))))) =
      ∑ ξ : ∀ i, IrreducibleCharacter k (G i),
        Module.finrank k (ρ.IntertwiningMap
          (externalTensorFamily (fun i => (ξ i).representation))) *
          ∏ i, Module.finrank k (characterSpace ((ξ i).representation.comp (φ i)) (χ i)) := by
  classical
  erw [finrank_intertwining_eq_sum_multiplicities
      (W := PiTensorProduct k
        (fun i => Representation.coindV (φ i) (characterRepresentation (χ i))))
      ρ (externalTensorFamily (fun i =>
        Representation.coind (φ i) (characterRepresentation (χ i)))),
    ← Equiv.sum_comp (IrreducibleCharacter.tensorFamilyEquiv (k := k) (G := G))]
  apply Finset.sum_congr rfl
  intro ξ _
  change multiplicity (IrreducibleCharacter.tensorFamily ξ) ρ *
    multiplicity (IrreducibleCharacter.tensorFamily ξ)
      (externalTensorFamily (fun i => Representation.coind (φ i)
        (characterRepresentation (χ i)))) = _
  rw [multiplicity_tensorFamily]
  have hr : multiplicity (IrreducibleCharacter.tensorFamily ξ) ρ =
      Module.finrank k (ρ.IntertwiningMap
        (externalTensorFamily (fun i => (ξ i).representation))) := by
    unfold multiplicity
    rw [finrank_intertwining_comm]
    apply finrank_intertwining_character_congr_right
    funext g
    simp only [IrreducibleCharacter.representation_character,
      IrreducibleCharacter.tensorFamily_val, externalTensorFamily_character]
  rw [hr]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact finrank_characterSpace_coind_hom (φ i) (ξ i).representation (χ i)

end FiniteGeneralLinear
