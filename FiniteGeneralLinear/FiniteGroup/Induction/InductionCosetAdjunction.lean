module

public import FiniteGeneralLinear.FiniteGroup.Induction.InductionCosets

/-!
# Frobenius reciprocity with induction on the left

The zeta multiplicity-one proof restricts an induced representation to a
subgroup. Its Mackey decomposition can be obtained from the characteristic-
free double-induced decomposition once induction is shown to be a left
adjoint. The inverse here sums over cosets, so it does not divide by the
order of the inducing subgroup.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear
open scoped BigOperators

variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (H : Subgroup G) (σ : Representation k H V) (ρ : Representation k G W)

/-- The summand in the coset version of the left Frobenius map. -/
def leftAdjunctionCosetTerm
    (B : Representation.IntertwiningMap σ (ρ.comp H.subtype)) (f : InducedSpace H σ) :
    RightCosets H → W :=
  Quotient.lift (fun x : G => ρ x⁻¹ (B (f.val x))) (by
    intro x y hxy
    have hh : y * x⁻¹ ∈ H := QuotientGroup.rightRel_apply.mp hxy
    let h : H := ⟨y * x⁻¹, hh⟩
    have hy : (h : G) * x = y := by simp [h, mul_assoc]
    have hf : f.val ((h : G) * x) = σ h (f.val x) := f.property h x
    rw [← hy, mul_inv_rev, hf, B.isIntertwining, map_mul, Module.End.mul_apply]
    simp [← Module.End.mul_apply, ← ρ.map_mul])

/-- The coset summand evaluated at a representative. -/
theorem leftAdjunctionCosetTerm_mk
    (B : Representation.IntertwiningMap σ (ρ.comp H.subtype)) (f : InducedSpace H σ) (x : G) :
    leftAdjunctionCosetTerm H σ ρ B f (rightCoset H x) = ρ x⁻¹ (B (f.val x)) := rfl

/-- Translation of an induced function reindexes the coset sum and applies
the target group action. -/
theorem leftAdjunctionCosetTerm_translate
    (B : Representation.IntertwiningMap σ (ρ.comp H.subtype)) (f : InducedSpace H σ)
    (g : G) (q : RightCosets H) :
    leftAdjunctionCosetTerm H σ ρ B (induced H σ g f) q =
      ρ g (leftAdjunctionCosetTerm H σ ρ B f (rightCosetTranslation H g q)) := by
  induction q using Quotient.inductionOn with
  | h x =>
    change leftAdjunctionCosetTerm H σ ρ B (induced H σ g f) (rightCoset H x) =
      ρ g (leftAdjunctionCosetTerm H σ ρ B f (rightCosetTranslation H g (rightCoset H x)))
    rw [rightCosetTranslation_mk, leftAdjunctionCosetTerm_mk, leftAdjunctionCosetTerm_mk]
    change ρ x⁻¹ (B (f.val (x * g))) = ρ g (ρ (x * g)⁻¹ (B (f.val (x * g))))
    rw [← Module.End.mul_apply, ← ρ.map_mul]
    congr 2
    group

variable [Fintype (RightCosets H)]

/-- Coset summation extends a subgroup intertwiner to an intertwiner from
induction, without any assumption on the subgroup order in `k`. -/
def modularInductionLeftLift
    (B : Representation.IntertwiningMap σ (ρ.comp H.subtype)) :
    (induced H σ).IntertwiningMap ρ where
  toLinearMap :=
    { toFun := fun f => ∑ q : RightCosets H, leftAdjunctionCosetTerm H σ ρ B f q
      map_add' := by
        intro f f'
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro q _
        induction q using Quotient.inductionOn with
        | h x =>
          change leftAdjunctionCosetTerm H σ ρ B (f + f') (rightCoset H x) =
            leftAdjunctionCosetTerm H σ ρ B f (rightCoset H x) +
              leftAdjunctionCosetTerm H σ ρ B f' (rightCoset H x)
          simp [leftAdjunctionCosetTerm_mk, map_add]
      map_smul' := by
        intro c f
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro q _
        induction q using Quotient.inductionOn with
        | h x =>
          change leftAdjunctionCosetTerm H σ ρ B (c • f) (rightCoset H x) =
            c • leftAdjunctionCosetTerm H σ ρ B f (rightCoset H x)
          simp [leftAdjunctionCosetTerm_mk, map_smul] }
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    change (∑ q : RightCosets H, leftAdjunctionCosetTerm H σ ρ B (induced H σ g f) q) =
      ρ g (∑ q : RightCosets H, leftAdjunctionCosetTerm H σ ρ B f q)
    simp_rw [leftAdjunctionCosetTerm_translate H σ ρ B f g]
    rw [← map_sum, Equiv.sum_comp (rightCosetTranslation H g)]

/-- Evaluation on the inducing delta function is the left Frobenius map. -/
def modularInductionLeftEvaluation (A : (induced H σ).IntertwiningMap ρ) :
    Representation.IntertwiningMap σ (ρ.comp H.subtype) where
  toLinearMap := A.toLinearMap.comp (inductionDelta σ)
  isIntertwining' h := by
    ext v
    change A (inductionDelta σ (σ h v)) = ρ h.val (A (inductionDelta σ v))
    rw [inductionDelta_translate, A.isIntertwining]

/-- The coset-sum extension recovers the original intertwiner on induction. -/
theorem modularInductionLeftLift_evaluation (A : (induced H σ).IntertwiningMap ρ) :
    modularInductionLeftLift H σ ρ (modularInductionLeftEvaluation H σ ρ A) = A := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  change (∑ q : RightCosets H, leftAdjunctionCosetTerm H σ ρ
    (modularInductionLeftEvaluation H σ ρ A) f q) = A f
  nth_rw 2 [← modularInduction_reconstruction σ f]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro q _
  have hq : rightCoset H q.out = q := Quotient.out_eq' q
  have he := leftAdjunctionCosetTerm_mk H σ ρ (modularInductionLeftEvaluation H σ ρ A) f q.out
  rw [hq] at he
  rw [he, A.isIntertwining]
  rfl

/-- Evaluation of the coset-sum extension recovers the subgroup intertwiner. -/
theorem modularInductionLeftEvaluation_lift
    (B : Representation.IntertwiningMap σ (ρ.comp H.subtype)) :
    modularInductionLeftEvaluation H σ ρ (modularInductionLeftLift H σ ρ B) = B := by
  classical
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  change (∑ q : RightCosets H, leftAdjunctionCosetTerm H σ ρ B (inductionDelta σ v) q) = B v
  rw [Finset.sum_eq_single (rightCoset H 1)]
  · rw [leftAdjunctionCosetTerm_mk]
    have hd : (inductionDelta σ v).val (1 : G) = v := by
      simpa using inductionDelta_apply_mem σ v (1 : H)
    simp [hd]
  · intro q _ hq
    induction q using Quotient.inductionOn with
    | h x =>
      change rightCoset H x ≠ rightCoset H 1 at hq
      have hx : x ∉ H := by
        intro hx
        apply hq
        apply Quotient.sound
        apply QuotientGroup.rightRel_apply.mpr
        simpa using H.inv_mem hx
      change leftAdjunctionCosetTerm H σ ρ B (inductionDelta σ v) (rightCoset H x) = 0
      rw [leftAdjunctionCosetTerm_mk, inductionDelta_apply_not_mem σ v x hx, map_zero, map_zero]
  · simp

/-- Left Frobenius reciprocity over an arbitrary field, with no division by
the subgroup order. -/
def modularInductionLeftAdjunction :
    (induced H σ).IntertwiningMap ρ ≃ₗ[k]
      Representation.IntertwiningMap σ (ρ.comp H.subtype) where
  toFun := modularInductionLeftEvaluation H σ ρ
  invFun := modularInductionLeftLift H σ ρ
  left_inv := modularInductionLeftLift_evaluation H σ ρ
  right_inv := modularInductionLeftEvaluation_lift H σ ρ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end FiniteGeneralLinear
