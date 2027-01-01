module

public import FiniteGeneralLinear.FiniteGroup.Mackey.Mackey

/-!
# Composition of equivariant kernels

The geometric Mackey correspondence identifies composition of induced
endomorphisms with convolution over the group divided by the inducing
subgroup order. All formulas use full finite sums.

## References

- Carmon2023, Theorem 2.7 and Definition 5.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {K G V : Type*} [Field K] [CharZero K] [Group G]
  [Fintype G] [AddCommGroup V] [Module K V]
  (H : Subgroup G) [Fintype H] (ρ : Representation K H V)

/-- Convolving with the kernel of an intertwiner recovers the intertwiner. -/
theorem kernelConvolution_kernelOfIntertwiner
    (A : (induced H ρ).IntertwiningMap (induced H ρ)) :
    kernelConvolution ρ ρ (kernelOfIntertwiner ρ ρ A) = A := by
  apply kernelOfIntertwiner_injective ρ ρ
  exact kernelOfIntertwiner_convolution ρ ρ _

/-- The product of induced endomorphisms is the normalized convolution of
their actual operator-valued Mackey kernels. -/
theorem kernelOfIntertwiner_mul
    (A B : (induced H ρ).IntertwiningMap (induced H ρ)) (g : G) :
    (kernelOfIntertwiner ρ ρ (A * B)).val g =
      (Fintype.card H : K)⁻¹ • ∑ x : G,
        (kernelOfIntertwiner ρ ρ A).val x *
          (kernelOfIntertwiner ρ ρ B).val (x⁻¹ * g) := by
  apply LinearMap.ext
  intro v
  change (A (B (inductionDelta ρ v))).val g = _
  calc
    _ = (kernelConvolution ρ ρ (kernelOfIntertwiner ρ ρ A)
        (B (inductionDelta ρ v))).val g := by
      rw [kernelConvolution_kernelOfIntertwiner]
    _ = (Fintype.card H : K)⁻¹ • ∑ x : G,
        (kernelOfIntertwiner ρ ρ A).val x ((B (inductionDelta ρ v)).val (x⁻¹ * g)) :=
      kernelConvolution_apply ρ ρ _ _ _
    _ = _ := by
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, Module.End.mul_apply]
      rfl

end FiniteGeneralLinear
