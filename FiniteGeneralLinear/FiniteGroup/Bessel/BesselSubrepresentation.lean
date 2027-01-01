module

public import FiniteGeneralLinear.FiniteGroup.Bessel.CharacterBessel
public import FiniteGeneralLinear.FiniteGroup.Constituents.IrreducibleEmbeddings

/-! # A constituent containing the character line has the same Bessel coefficient

An embedding which identifies the one-dimensional character spaces also
identifies their normalized matrix coefficients. This justifies computing
the Bessel function of the distinguished constituent on the full induced
representation, as in Carmon--Zelingher's convolution proof.

## References

- Related Bessel subrepresentation: Roditty2010, Chapter 6, §6.1, pp. 38–41; Math738Lectures,
  Theorem 7.11.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V W : Type*} [Field k] [CharZero k] [Group G]
  [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Module.Finite k W]
  {ρ : Representation k G V} {σ : Representation k G W}
  (H : Subgroup G) [Fintype H] (χ : Character k H)

theorem besselCoefficient_of_embedding
    (A : ρ.IntertwiningMap σ) (hA : Function.Injective A)
    (hρ : Module.finrank k (characterSpace (ρ.comp H.subtype) χ) = 1)
    (hσ : Module.finrank k (characterSpace (σ.comp H.subtype) χ) = 1) (g : G) :
    besselCoefficient ρ H χ g = besselCoefficient σ H χ g := by
  let AH : Representation.IntertwiningMap (ρ.comp H.subtype) (σ.comp H.subtype) :=
    { toLinearMap := A.toLinearMap
      isIntertwining' u := A.isIntertwining' u.val }
  let T := characterSpaceMap AH χ
  have hT : Function.Injective T := characterSpaceMap_injective AH χ hA
  let E : characterSpace (ρ.comp H.subtype) χ ≃ₗ[k]
      characterSpace (σ.comp H.subtype) χ :=
    LinearEquiv.ofBijective T ⟨hT,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (hρ.trans hσ.symm)).mp hT⟩
  let e : characterSpace (ρ.comp H.subtype) χ ≃ₗ[k] k :=
    LinearEquiv.ofFinrankEq _ _ (by simpa using hρ)
  let v : characterSpace (ρ.comp H.subtype) χ := e.symm 1
  let w : characterSpace (σ.comp H.subtype) χ := E v
  let ℓ := (characterFunctionalEquiv (σ.comp H.subtype) χ).symm
    (e.toLinearMap.comp E.symm.toLinearMap)
  have hw : ℓ w.val = 1 := by
    change e (E.symm (projectCharacterSpace (σ.comp H.subtype) χ w)) = 1
    rw [projectCharacterSpace_of_mem]
    change e (E.symm (E (e.symm 1))) = 1
    rw [E.symm_apply_apply, e.apply_symm_apply]
  have hv : (ℓ.comp AH) v.val = 1 := hw
  rw [besselCoefficient_eq_functional ρ H χ (ℓ.comp AH) v hv hρ,
    besselCoefficient_eq_functional σ H χ ℓ w hw hσ]
  change ℓ (A (ρ g v.val)) = ℓ (σ g (A v.val))
  rw [A.isIntertwining]

theorem besselCoefficient_of_subrepresentation
    (he : IsSubrepresentation ρ σ)
    (hρ : Module.finrank k (characterSpace (ρ.comp H.subtype) χ) = 1)
    (hσ : Module.finrank k (characterSpace (σ.comp H.subtype) χ) = 1) (g : G) :
    besselCoefficient ρ H χ g = besselCoefficient σ H χ g := by
  obtain ⟨A, hA⟩ := he
  exact besselCoefficient_of_embedding H χ A hA hρ hσ g

end FiniteGeneralLinear
