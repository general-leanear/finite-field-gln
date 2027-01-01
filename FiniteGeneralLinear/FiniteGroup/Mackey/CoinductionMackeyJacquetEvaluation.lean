module

public import FiniteGeneralLinear.FiniteGroup.Mackey.CoinductionMackeyStabilizer
public import FiniteGeneralLinear.FiniteGroup.Mackey.CoinductionMackeyConstituents

/-!
# Evaluation on a Jacquet cell covering the Levi quotient

Evaluation at a double-coset representative intertwines the action of its
right stabilizer with the original inducing action. When that stabilizer
maps onto the Levi quotient, evaluation on the Jacquet cell is injective:
every element of the right parabolic is a stabilizer element times a
kernel element, and kernel-fixed functions have the same value on the
latter factor. Covariance then determines the entire supported function.

Consequently a subquotient of this cell restricts to a subquotient of the
original inducing representation. This keeps the group action needed for
modular character comparisons; no semisimplicity assumption is used.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G H L V : Type*} [Field k] [Group G] [Group H] [Group L]
  [AddCommGroup V] [Module k V]

/-- Evaluation on a Jacquet orbit intertwines the action of the actual
right stabilizer with its action on the inducing space. -/
def coindOrbitJacquetEvaluation (φ : H →* G) (hφ : Function.Injective φ)
    (Q : Subgroup G) (ψ : Q →* L) (hψ : Function.Surjective ψ)
    (τ : Representation k H V) (w : G) :
    letI : AddCommGroup (coindJacquetSpace φ Q ψ τ) := Module.addCommMonoidToAddCommGroup k
    Representation.IntertwiningMap
      ((coindOrbitJacquetProjection φ Q ψ hψ τ
        (DoubleCoset.mk φ.range Q w)).range.toRepresentation.comp
          (ψ.comp (coindOrbitRightStabilizer φ Q w).subtype))
      (τ.comp (coindOrbitStabilizerToSource φ hφ Q w)) := by
  let : AddCommGroup (coindJacquetSpace φ Q ψ τ) := Module.addCommMonoidToAddCommGroup k
  refine {
    toLinearMap := {
      toFun := fun f => f.val.val.val w
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    isIntertwining' := ?_ }
  intro s
  ext f
  change (surjectiveJacquet ψ hψ ((Representation.coind φ τ).comp Q.subtype)
      (ψ s.val) f.val).val.val w =
    τ (coindOrbitStabilizerToSource φ hφ Q w s) (f.val.val.val w)
  rw [surjectiveJacquet_action]
  change f.val.val.val (w * s.val.val) = _
  have he : φ (coindOrbitStabilizerToSource φ hφ Q w s) * w = w * s.val.val := by
    rw [coindOrbitStabilizerToSource_apply]
    group
  rw [← he]
  exact f.val.val.property _ w

/-- If the right stabilizer covers the Levi quotient, a kernel-fixed
function supported on its double coset is determined by its value at the
representative. -/
theorem coindOrbitJacquetEvaluation_injective (φ : H →* G) (hφ : Function.Injective φ)
    (Q : Subgroup G) (ψ : Q →* L) (hψ : Function.Surjective ψ)
    (τ : Representation k H V) (w : G)
    (hsurj : Function.Surjective (ψ.comp (coindOrbitRightStabilizer φ Q w).subtype)) :
    Function.Injective (coindOrbitJacquetEvaluation φ hφ Q ψ hψ τ w) := by
  let : AddCommGroup (coindJacquetSpace φ Q ψ τ) := Module.addCommMonoidToAddCommGroup k
  classical
  intro f f' heval
  change f.val.val.val w = f'.val.val.val w at heval
  have hzero (t : (coindOrbitJacquetProjection φ Q ψ hψ τ
      (DoubleCoset.mk φ.range Q w)).range.toSubmodule) (g : G)
      (hg : DoubleCoset.mk φ.range Q g ≠ DoubleCoset.mk φ.range Q w) :
      t.val.val.val g = 0 := by
    obtain ⟨v, hv⟩ := t.property
    have h := congrArg (fun x : coindJacquetSpace φ Q ψ τ => x.val.val g) hv
    change (if DoubleCoset.mk φ.range Q g = DoubleCoset.mk φ.range Q w
      then v.val.val g else 0) = t.val.val.val g at h
    rw [ite_eq_right hg] at h
    exact h.symm
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext g
  by_cases hg : DoubleCoset.mk φ.range Q g = DoubleCoset.mk φ.range Q w
  · obtain ⟨a, ha, b, hb, hfac⟩ := DoubleCoset.eq.mp hg.symm
    obtain ⟨u, hu⟩ := ha
    let b' : Q := ⟨b, hb⟩
    obtain ⟨s, hs⟩ := hsurj (ψ b')
    let z : ψ.ker := ⟨s.val⁻¹ * b', by
      change ψ (s.val⁻¹ * b') = 1
      change ψ s.val = ψ b' at hs
      rw [map_mul, map_inv, hs, inv_mul_cancel]⟩
    have hmul : (w * s.val.val) * z.val.val = w * b := by
      change (w * s.val.val) * (s.val.val⁻¹ * b) = w * b
      group
    have hfixed (t : coindJacquetSpace φ Q ψ τ) :
        t.val.val (w * b) = t.val.val (w * s.val.val) := by
      have h := congrArg (fun x : Representation.coindV φ τ => x.val (w * s.val.val))
        (t.property z)
      change t.val.val ((w * s.val.val) * z.val.val) = t.val.val (w * s.val.val) at h
      rwa [hmul] at h
    have hsource : w * s.val.val =
        φ (coindOrbitStabilizerToSource φ hφ Q w s) * w := by
      rw [coindOrbitStabilizerToSource_apply]
      group
    rw [hfac, ← hu, mul_assoc, f.val.val.property, f'.val.val.property,
      hfixed f.val, hfixed f'.val, hsource, f.val.val.property, f'.val.val.property, heval]
  · rw [hzero f g hg, hzero f' g hg]

variable {W : Type*} [AddCommGroup W] [Module k W]

/-- A constituent on a cell whose intersection covers the Levi restricts
to a subquotient of the original inducing data on that intersection. -/
theorem coindOrbitJacquet_subquotient_inducing_of_surjective
    (φ : H →* G) (hφ : Function.Injective φ) (Q : Subgroup G)
    (ψ : Q →* L) (hψ : Function.Surjective ψ) (τ : Representation k H V) (w : G)
    (hsurj : Function.Surjective (ψ.comp (coindOrbitRightStabilizer φ Q w).subtype))
    (α : Representation k L W)
    (hα : letI : AddCommGroup (coindJacquetSpace φ Q ψ τ) :=
        Module.addCommMonoidToAddCommGroup k
      IsSubquotient α
        (coindOrbitJacquetProjection φ Q ψ hψ τ
          (DoubleCoset.mk φ.range Q w)).range.toRepresentation) :
    IsSubquotient (α.comp (ψ.comp (coindOrbitRightStabilizer φ Q w).subtype))
      (τ.comp (coindOrbitStabilizerToSource φ hφ Q w)) := by
  let : AddCommGroup (coindJacquetSpace φ Q ψ τ) := Module.addCommMonoidToAddCommGroup k
  have hemb : IsSubrepresentation
      ((coindOrbitJacquetProjection φ Q ψ hψ τ
        (DoubleCoset.mk φ.range Q w)).range.toRepresentation.comp
          (ψ.comp (coindOrbitRightStabilizer φ Q w).subtype))
      (τ.comp (coindOrbitStabilizerToSource φ hφ Q w)) :=
    ⟨coindOrbitJacquetEvaluation φ hφ Q ψ hψ τ w,
      coindOrbitJacquetEvaluation_injective φ hφ Q ψ hψ τ w hsurj⟩
  exact (hα.comp _).trans hemb.isSubquotient

end FiniteGeneralLinear
