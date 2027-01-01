module

public import FiniteGeneralLinear.Whittaker.Derivatives.BernsteinZelevinsky
public import FiniteGeneralLinear.Whittaker.Characters.RadicalOrbits
public import FiniteGeneralLinear.FiniteGroup.Induction.InductionRelabeling

/-! # Concrete character eigenspaces for the derivative functors

## References

- Carmon2023, §6.1.2; Math738Lectures,
Bernstein–Zelevinsky derivative construction and
Theorem
  6.8; Moshe2008, Chapter 6.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F V : Type*} [Field F] {n : ℕ} [AddCommGroup V] [Module ℂ V]

/-- Restricting to the inertia group does not change the radical. -/
def inertiaKernelEquiv : (inertiaQuotient (F := F) (n := n)).ker ≃*
    (mirabolicQuotient (F := F) (n := n + 1)).ker where
  toFun u := ⟨u.val.val, congrArg Subtype.val u.property⟩
  invFun u := ⟨⟨u.val, by
    change mirabolicQuotient u.val ∈ mirabolic n
    rw [u.property]
    exact (mirabolic n).one_mem⟩, Subtype.ext u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The inertia character restricts on the radical kernel to the standard radical character. -/
theorem inertiaCharacter_kernel (ψ : AddChar F ℂ)
    (u : (inertiaQuotient (F := F) (n := n)).ker) :
    inertiaCharacter ψ u.val = radicalCharacter ψ (inertiaKernelEquiv u) := by
  obtain ⟨x, hx⟩ := radicalEquiv.surjective (inertiaKernelEquiv u)
  have he : u.val.val = radicalEmbedding x := congrArg Subtype.val hx.symm
  apply Units.ext
  rw [inertiaCharacter_apply, ← hx]
  change ψ (u.val.val.val.val (Fin.last n).castSucc (Fin.last (n + 1))) =
    (radicalCharacter ψ (radicalEquiv (Multiplicative.ofAdd x.toAdd)) : ℂ)
  rw [radicalCharacter_radical, he]
  exact congrArg ψ (affineMatrix_column 1 x.toAdd (Fin.last n))

/-- The space of `Φ⁻` is the standard nontrivial radical eigenspace. -/
theorem phiMinusSpace_eq (ψ : AddChar F ℂ)
    (π : Representation ℂ (mirabolic (F := F) (n + 1)) V) :
    Representation.invariants
      ((characterTwist (π.comp (mirabolicInertia n).subtype) (inertiaCharacter ψ)⁻¹).comp
        inertiaQuotient.ker.subtype) =
      jacquet π mirabolicQuotient.ker (radicalCharacter ψ) := by
  ext v
  change v ∈ characterSpace
    (π.comp ((mirabolicInertia n).subtype.comp inertiaQuotient.ker.subtype))
      ((inertiaCharacter ψ).comp inertiaQuotient.ker.subtype) ↔ _
  rw [mem_characterSpace]
  constructor
  · intro hv u
    have he := hv (inertiaKernelEquiv.symm u)
    simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, inertiaCharacter_kernel] at he
    change π (inertiaKernelEquiv (inertiaKernelEquiv.symm u)).val v = _ at he
    simpa using he
  · intro hv u
    change π u.val.val v = (inertiaCharacter ψ u.val : ℂ) • v
    rw [inertiaCharacter_kernel]
    exact hv (inertiaKernelEquiv u)

/-- The two presentations of the character derivative space agree by the identity map. -/
def phiMinusSpaceEquiv (ψ : AddChar F ℂ)
    (π : Representation ℂ (mirabolic (F := F) (n + 1)) V) :
    Representation.invariants
      ((characterTwist (π.comp (mirabolicInertia n).subtype) (inertiaCharacter ψ)⁻¹).comp
        inertiaQuotient.ker.subtype) ≃ₗ[ℂ]
      jacquet π mirabolicQuotient.ker (radicalCharacter ψ) :=
  LinearEquiv.ofEq _ _ (phiMinusSpace_eq ψ π)

/-- Pullback of `Ψ⁻` is the full mirabolic action on radical-fixed vectors. -/
def psiPlusMinusEquiv (π : Representation ℂ (mirabolic (F := F) n) V) :
    Representation.Equiv (psiPlus (psiMinus π))
      (Representation.toInvariants π mirabolicQuotient.ker) :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ _) (by
    intro g
    ext v
    exact (splitJacquet_action mirabolicQuotient mirabolicSection
      mirabolicQuotient_section π g v).symm)

/-- Re-extending the character derivative recovers the inertia action on the eigenspace. -/
def phiMinusExtensionEquiv (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (π : Representation ℂ (mirabolic (F := F) (n + 1)) V) :
    Representation.Equiv
      (characterTwist ((phiMinus ψ π).comp inertiaQuotient) (inertiaCharacter ψ))
      ((inertiaRepresentation mirabolicQuotient.ker (radicalCharacter ψ) π).comp
        (MulEquiv.subgroupCongr (radicalCharacter_inertia ψ hψ).symm).toMonoidHom) :=
  Representation.Equiv.mk (phiMinusSpaceEquiv ψ π) (by
    intro g
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (inertiaCharacter ψ g : ℂ) •
      ((phiMinus ψ π (inertiaQuotient g) v).val) = π g.val v.val
    exact (twistedSplitJacquet_action inertiaQuotient inertiaSection inertiaQuotient_section
      (inertiaCharacter ψ) (π.comp (mirabolicInertia n).subtype) g v).symm)

/-- The induced nontrivial-character part is `Φ⁺ Φ⁻`. -/
def phiPlusMinusEquiv (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (π : Representation ℂ (mirabolic (F := F) (n + 1)) V) :
    Representation.Equiv (phiPlus ψ (phiMinus ψ π))
      (induced (characterInertia mirabolicQuotient.ker (radicalCharacter ψ))
        (inertiaRepresentation mirabolicQuotient.ker (radicalCharacter ψ) π)) := by
  let e := MulEquiv.subgroupCongr (radicalCharacter_inertia (n := n) ψ hψ).symm
  have he : (characterInertia mirabolicQuotient.ker (radicalCharacter ψ)).subtype.comp
      e.toMonoidHom = (mirabolicInertia (F := F) n).subtype := by
    ext g
    rfl
  have ei := coindDomainEquiv e
    (characterInertia mirabolicQuotient.ker (radicalCharacter ψ)).subtype
    (inertiaRepresentation mirabolicQuotient.ker (radicalCharacter ψ) π)
  rw [he] at ei
  exact (coindEquiv (mirabolicInertia n).subtype (phiMinusExtensionEquiv ψ hψ π)).trans
    ei.symm

/-- The fundamental Bernstein--Zelevinsky splitting of
a mirabolic representation. -/
def bernsteinZelevinskySplitting [Finite F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (π : Representation ℂ (mirabolic (F := F) (n + 1)) V) :
    π.Equiv ((phiPlus ψ (phiMinus ψ π)).prod (psiPlus (psiMinus π))) := by
  let := Fintype.ofFinite (mirabolicQuotient (F := F) (n := n + 1)).ker
  exact (inertiaSplittingEquiv mirabolicQuotient.ker (radicalCharacter ψ)
      (radicalCharacter_ne_one ψ hψ) (radicalCharacter_orbit ψ hψ) π).trans
    (representationProdEquiv (phiPlusMinusEquiv ψ hψ π).symm (psiPlusMinusEquiv π).symm)

end FiniteGeneralLinear.Whittaker
