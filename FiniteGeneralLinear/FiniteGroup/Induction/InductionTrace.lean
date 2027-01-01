module

public import FiniteGeneralLinear.FiniteGroup.Mackey.Mackey
public import FiniteGeneralLinear.FiniteGroup.Induction.InductionDimension
public import FiniteGeneralLinear.LinearAlgebra.TracePi

/-! # The trace of an induced intertwiner

Coset coordinates identify induction with a finite product of copies of
the inducing space. Every diagonal block of an equivariant endomorphism
is the value of its Mackey kernel at the identity. Its trace is therefore
the coset count times the trace of that one kernel value.

## References

- Carmon2023, proof of Theorem 5.28, the induced coset-basis trace
computation.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Module.Finite K V]

variable {G : Type*} [Group G] (H : Subgroup G) (ρ : Representation K H V)

omit [Module.Finite K V] in
open Classical in
/-- A single coset-coordinate vector is a translate of the inducing delta vector. -/
theorem inducedSpaceCosetEquiv_symm_single (q : RightCosets H) (v : V) :
    (inducedSpaceCosetEquiv H ρ).symm (Pi.single q v) =
      induced H ρ q.out⁻¹ (inductionDelta ρ v) := by
  apply (inducedSpaceCosetEquiv H ρ).injective
  funext r
  rw [LinearEquiv.apply_symm_apply]
  change (Pi.single q v : RightCosets H → V) r = (inductionDelta ρ v).val (r.out * q.out⁻¹)
  by_cases hr : r = q
  · subst r
    rw [mul_inv_cancel, Pi.single_eq_same]
    have he := inductionDelta_apply_mem ρ v (1 : H)
    simpa only [OneMemClass.coe_one, map_one, Module.End.one_apply] using he.symm
  · have hn : r.out * q.out⁻¹ ∉ H := by
      intro h
      have he : rightCoset H r.out = rightCoset H q.out :=
        Quotient.sound (QuotientGroup.rightRel_apply.mpr (by
          simpa only [mul_inv_rev, inv_inv] using H.inv_mem h))
      have ho (s : RightCosets H) : rightCoset H s.out = s := Quotient.out_eq' s
      rw [ho, ho] at he
      exact hr he
    rw [Pi.single_eq_of_ne hr, inductionDelta_apply_not_mem ρ v _ hn]

open Classical in
/-- The trace of an induced endomorphism is the subgroup index times its kernel trace at one. -/
theorem trace_induced_intertwiner [Finite G]
    (A : (induced H ρ).IntertwiningMap (induced H ρ)) :
    LinearMap.trace K (InducedSpace H ρ) A.toLinearMap =
      (H.index : K) * LinearMap.trace K V
        ((kernelOfIntertwiner ρ ρ A).val 1) := by
  let := Fintype.ofFinite (RightCosets H)
  let e := inducedSpaceCosetEquiv H ρ
  have hdiag (q : RightCosets H) :
      (LinearMap.proj q) ∘ₗ e.conj A.toLinearMap ∘ₗ
        (LinearMap.single K (fun _ : RightCosets H => V) q) =
      (kernelOfIntertwiner ρ ρ A).val 1 := by
    apply LinearMap.ext
    intro v
    change (A ((inducedSpaceCosetEquiv H ρ).symm (Pi.single q v))).val q.out =
      (A (inductionDelta ρ v)).val 1
    rw [inducedSpaceCosetEquiv_symm_single H ρ q v]
    have hcomm := congrArg (fun L : InducedSpace H ρ →ₗ[K] InducedSpace H ρ =>
      L (inductionDelta ρ v)) (A.isIntertwining' q.out⁻¹)
    change A (induced H ρ q.out⁻¹ (inductionDelta ρ v)) =
      induced H ρ q.out⁻¹ (A (inductionDelta ρ v)) at hcomm
    rw [hcomm, induced_apply, mul_inv_cancel]
  calc
    _ = LinearMap.trace K (RightCosets H → V) (e.conj A.toLinearMap) :=
      (LinearMap.trace_conj' A.toLinearMap e).symm
    _ = ∑ q : RightCosets H, LinearMap.trace K V
        ((LinearMap.proj q) ∘ₗ e.conj A.toLinearMap ∘ₗ
          (LinearMap.single K (fun _ : RightCosets H => V) q)) := trace_pi_end _
    _ = ∑ _q : RightCosets H, LinearMap.trace K V
        ((kernelOfIntertwiner ρ ρ A).val 1) := by
      apply Finset.sum_congr rfl
      intro q _
      exact congrArg (LinearMap.trace K V) (hdiag q)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      rw [← Nat.card_eq_fintype_card]
      exact congrArg (Nat.cast : ℕ → K)
        (Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel H))

end FiniteGeneralLinear
