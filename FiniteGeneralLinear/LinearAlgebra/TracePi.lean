module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Pi

/-! # Traces on finite products of vector spaces

Coordinate inclusions and projections decompose the identity. Cyclicity
of the trace then gives the sum of the diagonal block traces.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {K I V : Type*} [Field K] [Fintype I] [AddCommGroup V] [Module K V]
  [Module.Finite K V]

/-- The trace of a finite function-space endomorphism is the sum of its diagonal block traces. -/
theorem trace_pi_end [DecidableEq I] (A : Module.End K (I → V)) :
    LinearMap.trace K (I → V) A = ∑ i : I,
      LinearMap.trace K V ((LinearMap.proj i) ∘ₗ A ∘ₗ (LinearMap.single K (fun _ : I => V) i)) := by
  have hid : (1 : Module.End K (I → V)) = ∑ i : I,
      (LinearMap.single K (fun _ : I => V) i) ∘ₗ (LinearMap.proj i) := by
    apply LinearMap.ext
    intro f
    funext j
    simp only [Module.End.one_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, LinearMap.single_apply, Finset.sum_apply]
    simp
  calc
    _ = LinearMap.trace K (I → V) (A * ∑ i : I,
        (LinearMap.single K (fun _ : I => V) i) ∘ₗ (LinearMap.proj i)) := by rw [← hid, mul_one]
    _ = ∑ i : I, LinearMap.trace K (I → V)
        ((A ∘ₗ (LinearMap.single K (fun _ : I => V) i)) ∘ₗ (LinearMap.proj i)) := by
      rw [Finset.mul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rfl
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [LinearMap.trace_comp_comm', ← LinearMap.comp_assoc]

end FiniteGeneralLinear
