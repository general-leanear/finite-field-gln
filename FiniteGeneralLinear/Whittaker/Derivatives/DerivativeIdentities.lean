module

public import FiniteGeneralLinear.Whittaker.Derivatives.DerivativeSpaces
public import FiniteGeneralLinear.FiniteGroup.Jacquet.CharacterInduction

/-! # Identity and vanishing composites of the derivative functors

## References

- Carmon2023, §6.1.2; Math738Lectures, Theorem 6.8; Moshe2008,
Chapter 6.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F V : Type*} [Field F] {n : ℕ} [AddCommGroup V] [Module ℂ V]

theorem radical_le_inertia :
    (mirabolicQuotient (F := F) (n := n + 1)).ker ≤ mirabolicInertia n := by
  intro g hg
  change mirabolicQuotient g ∈ mirabolic n
  rw [show mirabolicQuotient g = 1 from hg]
  exact (mirabolic n).one_mem

/-- The inducing representation in `Φ⁺` restricts to the prescribed radical character. -/
theorem phiInducing_radical_action (ψ : AddChar F ℂ)
    (σ : Representation ℂ (mirabolic (F := F) n) V)
    (u : (mirabolicQuotient (F := F) (n := n + 1)).ker) (v : V) :
    characterTwist (σ.comp inertiaQuotient) (inertiaCharacter ψ)
      (Subgroup.inclusion radical_le_inertia u) v = (radicalCharacter ψ u : ℂ) • v := by
  let u' := inertiaKernelEquiv.symm u
  have he : Subgroup.inclusion radical_le_inertia u = u'.val := rfl
  rw [he, characterTwist_apply]
  change (inertiaCharacter ψ u'.val : ℂ) • σ (inertiaQuotient u'.val) v = _
  rw [u'.property, σ.map_one, Module.End.one_apply, inertiaCharacter_kernel]
  simp [u']

/-- The smaller mirabolic acts by its diagonal embedding. -/
theorem phiMinus_apply (ψ : AddChar F ℂ)
    (π : Representation ℂ (mirabolic (F := F) (n + 1)) V)
    (g : mirabolic (F := F) n) (v : PhiMinusSpace ψ π) :
    (phiMinus ψ π g v).val = π (mirabolicSection g.val) v.val := by
  change ((inertiaCharacter ψ (inertiaSection g))⁻¹ : ℂˣ).val •
    π (mirabolicSection g.val) v.val = _
  rw [inertiaCharacter_section, inv_one, Units.val_one, one_smul]

theorem phiInducing_section_action (ψ : AddChar F ℂ)
    (σ : Representation ℂ (mirabolic (F := F) n) V)
    (g : mirabolic (F := F) n) (v : V) :
    characterTwist (σ.comp inertiaQuotient) (inertiaCharacter ψ) (inertiaSection g) v =
      σ g v := by
  change (inertiaCharacter ψ (inertiaSection g) : ℂ) •
    σ (inertiaQuotient (inertiaSection g)) v = _
  rw [inertiaCharacter_section, inertiaQuotient_section, Units.val_one, one_smul]

/-- Taking the character derivative undoes character induction. -/
def phiMinusPlusEquiv (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (σ : Representation ℂ (mirabolic (F := F) n) V) :
    Representation.Equiv (phiMinus ψ (phiPlus ψ σ)) σ := by
  let E := (phiMinusSpaceEquiv ψ (phiPlus ψ σ)).trans
    (inducedCharacterSpaceEquiv mirabolicQuotient.ker (mirabolicInertia n)
      radical_le_inertia (radicalCharacter ψ)
      (characterTwist (σ.comp inertiaQuotient) (inertiaCharacter ψ))
      (phiInducing_radical_action ψ σ) (radicalCharacter_inertia ψ hψ).symm)
  refine Representation.Equiv.mk E ?_
  intro g
  apply LinearMap.ext
  intro f
  change (phiMinus ψ (phiPlus ψ σ) g f).val.val 1 = σ g (f.val.val 1)
  have ha := congrArg (fun f => f.val 1) (phiMinus_apply ψ (phiPlus ψ σ) g f)
  change (phiMinus ψ (phiPlus ψ σ) g f).val.val 1 =
    f.val.val (1 * (mirabolicSection g.val)) at ha
  calc
    (phiMinus ψ (phiPlus ψ σ) g f).val.val 1 =
        f.val.val (1 * mirabolicSection g.val) := ha
    _ = f.val.val ((inertiaSection g).val * 1) :=
      congrArg f.val.val (by rw [one_mul, mul_one]; rfl)
    _ = _ := (f.val.property (inertiaSection g) 1).trans
      (phiInducing_section_action ψ σ g (f.val.val 1))

/-- `Ψ⁻ Φ⁺ = 0`. -/
theorem psiMinus_phiPlus_eq_bot (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (σ : Representation ℂ (mirabolic (F := F) n) V) :
    PsiMinusSpace (phiPlus ψ σ) = ⊥ :=
  induced_invariants_eq_bot mirabolicQuotient.ker (mirabolicInertia n)
    radical_le_inertia (radicalCharacter ψ)
    (characterTwist (σ.comp inertiaQuotient) (inertiaCharacter ψ))
    (phiInducing_radical_action ψ σ) (radicalCharacter_ne_one ψ hψ)

/-- `Φ⁻ Ψ⁺ = 0`. -/
theorem phiMinus_psiPlus_eq_bot (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (σ : Representation ℂ (GeneralLinear (n + 1) F) V) :
    PhiMinusSpace ψ (psiPlus σ) = ⊥ := by
  classical
  unfold PhiMinusSpace
  rw [phiMinusSpace_eq]
  obtain ⟨u, hu⟩ : ∃ u : (mirabolicQuotient (F := F) (n := n + 1)).ker,
      radicalCharacter ψ u ≠ 1 := by
    by_contra h
    apply radicalCharacter_ne_one (n := n) ψ hψ
    apply DFunLike.ext
    intro u
    exact not_exists_not.mp h u
  apply eq_bot_iff.mpr
  intro v hv
  change v = 0
  have he := hv u
  change σ (mirabolicQuotient u.val) v = (radicalCharacter ψ u : ℂ) • v at he
  rw [u.property, σ.map_one, Module.End.one_apply] at he
  have hz : ((radicalCharacter ψ u : ℂ) - 1) • v = 0 := by
    rw [sub_smul, one_smul, ← he, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (fun h => hu (Units.ext h)))

instance mirabolic_zero_subsingleton : Subsingleton (mirabolic (F := F) 0) := by
  apply subsingleton_of_forall_eq (1 : mirabolic (F := F) 0)
  intro g
  apply Subtype.ext
  apply Units.ext
  ext i j
  have hi : i = Fin.last 0 := by apply Fin.ext; omega
  rw [hi]
  exact mirabolic_last g j

/-- In degree one only the untwisted term remains. -/
def bernsteinZelevinskyBase (π : Representation ℂ (mirabolic (F := F) 0) V) :
    π.Equiv (psiPlus (psiMinus π)) :=
  Representation.Equiv.mk {
    toFun v := ⟨v, fun u => by
      change π u.val v = v
      rw [Subsingleton.elim u.val 1, π.map_one]
      rfl⟩
    invFun v := v.val
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl } (by
      intro g
      ext v
      change π g v = π (mirabolicSection (mirabolicQuotient g)) v
      exact congrArg (fun a => π a v) (Subsingleton.elim _ _))

end FiniteGeneralLinear.Whittaker
