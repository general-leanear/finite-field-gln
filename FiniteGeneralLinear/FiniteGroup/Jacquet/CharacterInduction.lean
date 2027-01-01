module

public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterInertia

/-! # Recovering inducing data from a radical character eigenspace

## References

- Carmon2023, §2.1, Theorems 2.5–2.7 (Frobenius reciprocity and
Mackey theory); Theorem 3.15;
  Moshe2008, §4.1 (parabolic induction).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  (N H : Subgroup G) [N.Normal] (hNH : N ≤ H) (χ : Character ℂ N)
  (τ : Representation ℂ H V)
  (hτ : ∀ u : N, ∀ v, τ (Subgroup.inclusion hNH u) v = (χ u : ℂ) • v)

include hNH hτ

/-- An eigenfunction can be nonzero only on the inertia subgroup. -/
theorem induced_character_support (f : jacquet (induced H τ) N χ)
    (g : G) (hg : f.val.val g ≠ 0) : g ∈ characterInertia N χ := by
  intro u
  have hr := congrArg (fun f : InducedSpace H τ => f.val g) (f.property u)
  change f.val.val (g * u.val) = (χ u : ℂ) • f.val.val g at hr
  have hl := f.val.property (Subgroup.inclusion hNH (MulAut.conjNormal g u)) g
  have he : (MulAut.conjNormal g u).val * g = g * u.val := by
    rw [MulAut.conjNormal_apply]; group
  change f.val.val ((MulAut.conjNormal g u).val * g) = _ at hl
  rw [he, hτ] at hl
  have hz : ((χ (MulAut.conjNormal g u) : ℂ) - (χ u : ℂ)) • f.val.val g = 0 := by
    rw [sub_smul, ← hl, hr, sub_self]
  apply Units.ext
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hg)

omit [N.Normal] in
/-- A delta function at the inducing subgroup has the prescribed radical character. -/
theorem inductionDelta_mem_jacquet (v : V) :
    inductionDelta τ v ∈ jacquet (induced H τ) N χ := by
  classical
  intro u
  apply Subtype.ext
  funext g
  change (inductionDelta τ v).val (g * u.val) = (χ u : ℂ) • (inductionDelta τ v).val g
  by_cases hg : g ∈ H
  · let g' : H := ⟨g, hg⟩
    have hg' : (inductionDelta τ v).val g = τ g' v := inductionDelta_apply_mem τ v g'
    have hgu : (inductionDelta τ v).val (g * u.val) =
        τ (g' * Subgroup.inclusion hNH u) v :=
      inductionDelta_apply_mem τ v (g' * Subgroup.inclusion hNH u)
    rw [hgu, hg', τ.map_mul, Module.End.mul_apply, hτ, map_smul]
  · have hgu : g * u.val ∉ H := fun h => hg ((H.mul_mem_cancel_right (hNH u.property)).mp h)
    rw [inductionDelta_apply_not_mem _ _ _ hgu, inductionDelta_apply_not_mem _ _ _ hg,
      smul_zero]

/-- Evaluation at one recovers the inducing space from its radical eigenspace. -/
def inducedCharacterSpaceEquiv (hH : H = characterInertia N χ) :
    jacquet (induced H τ) N χ ≃ₗ[ℂ] V where
  toFun f := f.val.val 1
  invFun v := ⟨inductionDelta τ v, inductionDelta_mem_jacquet N H hNH χ τ hτ v⟩
  left_inv f := by
    classical
    apply Subtype.ext
    apply Subtype.ext
    funext g
    change (inductionDelta τ (f.val.val 1)).val g = f.val.val g
    by_cases hg : g ∈ H
    · have hd := inductionDelta_apply_mem τ (f.val.val 1) (⟨g, hg⟩ : H)
      have hf := f.val.property (⟨g, hg⟩ : H) 1
      simpa using hd.trans hf.symm
    · rw [inductionDelta_apply_not_mem _ _ _ hg]
      by_contra hf
      apply hg
      rw [hH]
      exact induced_character_support N H hNH χ τ hτ f g (Ne.symm hf)
  right_inv v := by
    change (inductionDelta τ v).val (1 : H).val = v
    rw [inductionDelta_apply_mem, τ.map_one]
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Induction carrying a nontrivial radical character has no radical-fixed vectors. -/
theorem induced_invariants_eq_bot (hχ : χ ≠ 1) :
    Representation.invariants ((induced H τ).comp N.subtype) = ⊥ := by
  classical
  obtain ⟨u, hu⟩ : ∃ u : N, χ u ≠ 1 := by
    by_contra h
    apply hχ
    apply DFunLike.ext
    intro u
    exact not_exists_not.mp h u
  apply eq_bot_iff.mpr
  intro f hf
  change f = 0
  apply Subtype.ext
  funext g
  let u' := MulAut.conjNormal g⁻¹ u
  have hr := congrArg (fun f : InducedSpace H τ => f.val g) (hf u')
  change f.val (g * u'.val) = f.val g at hr
  have hl := f.property (Subgroup.inclusion hNH u) g
  rw [hτ] at hl
  change f.val (u.val * g) = (χ u : ℂ) • f.val g at hl
  have he : g * u'.val = u.val * g := by dsimp [u']; group
  rw [he, hl] at hr
  have hz : ((χ u : ℂ) - 1) • f.val g = 0 := by rw [sub_smul, one_smul, hr, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left
    (sub_ne_zero.mpr (fun h => hu (Units.ext h)))

end FiniteGeneralLinear
