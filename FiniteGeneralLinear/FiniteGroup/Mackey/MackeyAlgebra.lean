module

public import FiniteGeneralLinear.FiniteGroup.Mackey.Mackey
public import Mathlib.Algebra.Algebra.TransferInstance

/-!
# The convolution algebra in Theorem 2.7

The algebra structure is transported from intertwining endomorphisms.
`mackeyAlgebra_mul_apply` identifies its multiplication with the normalized
operator-valued convolution, so it is the concrete kernel algebra of the thesis.

## References

- Carmon2023, §2.1, Theorem 2.7 (geometric Mackey isomorphism) and
Remark 2.8 (stabilizer action);
  Math738Lectures, Chapter 2, “Harmonic analysis for finite groups.”
-/

@[expose] public section

namespace FiniteGeneralLinear

open scoped BigOperators

variable {k G V : Type*} [Field k] [CharZero k] [Group G] [Fintype G]
  [AddCommGroup V] [Module k V] {H : Subgroup G} [Fintype H]
  (ρ : Representation k H V)

/-- Equivariant endomorphism kernels, with convolution multiplication. -/
def MackeyAlgebra : Type _ := MackeyKernel ρ ρ

/-- The equivalence used to transport the algebra operations. -/
noncomputable def mackeyAlgebraToEnd :
    MackeyAlgebra ρ ≃ (induced H ρ).IntertwiningMap (induced H ρ) :=
  (mackeyGeometric ρ ρ).symm.toEquiv

noncomputable instance : Semiring (MackeyAlgebra ρ) :=
  (mackeyAlgebraToEnd ρ).semiring

noncomputable instance : Algebra k (MackeyAlgebra ρ) :=
  (mackeyAlgebraToEnd ρ).algebra k

/-- The algebra isomorphism asserted at the end of Theorem 2.7. -/
noncomputable def mackeyAlgebraEquiv :
    (induced H ρ).IntertwiningMap (induced H ρ) ≃ₐ[k] MackeyAlgebra ρ :=
  ((mackeyAlgebraToEnd ρ).algEquiv k).symm

/-- View an algebra element as an equivariant kernel. -/
def MackeyAlgebra.kernel (T : MackeyAlgebra ρ) : MackeyKernel ρ ρ := T

/-- The inverse geometric Mackey equivalence realizes a kernel as its convolution operator. -/
theorem mackeyGeometric_symm_eq_convolution (T : MackeyKernel ρ ρ) :
    (mackeyGeometric ρ ρ).symm T = kernelConvolution ρ ρ T := by
  apply (mackeyGeometric ρ ρ).injective
  exact (mackeyGeometric ρ ρ).apply_symm_apply T |>.trans
    (kernelOfIntertwiner_convolution ρ ρ T).symm

/-- Addition in the transported algebra is pointwise addition of kernels. -/
theorem mackeyAlgebra_add (T S : MackeyAlgebra ρ) :
    MackeyAlgebra.kernel ρ (T + S) = MackeyAlgebra.kernel ρ T + MackeyAlgebra.kernel ρ S := by
  change (mackeyGeometric ρ ρ)
    ((mackeyGeometric ρ ρ).symm (MackeyAlgebra.kernel ρ T) +
      (mackeyGeometric ρ ρ).symm (MackeyAlgebra.kernel ρ S)) = _
  simp

/-- Scalar multiplication in the algebra is pointwise scalar multiplication. -/
theorem mackeyAlgebra_smul (a : k) (T : MackeyAlgebra ρ) :
    MackeyAlgebra.kernel ρ (a • T) = a • MackeyAlgebra.kernel ρ T := by
  change (mackeyGeometric ρ ρ) (a • (mackeyGeometric ρ ρ).symm (MackeyAlgebra.kernel ρ T)) = _
  simp

/-- The convolution identity is the inducing representation supported on `H`. -/
theorem mackeyAlgebra_one_apply (g : G) (v : V) :
    (MackeyAlgebra.kernel ρ 1).val g v = (inductionDelta ρ v).val g := rfl

/-- Multiplication is convolution, divided by the order of the inducing subgroup. -/
theorem mackeyAlgebra_mul_apply (T S : MackeyAlgebra ρ) (g : G) (v : V) :
    (MackeyAlgebra.kernel ρ (T * S)).val g v = (Fintype.card H : k)⁻¹ •
      ∑ x : G, (MackeyAlgebra.kernel ρ T).val x
        ((MackeyAlgebra.kernel ρ S).val (x⁻¹ * g) v) := by
  change (kernelOfIntertwiner ρ ρ
    ((mackeyGeometric ρ ρ).symm (MackeyAlgebra.kernel ρ T) *
      (mackeyGeometric ρ ρ).symm (MackeyAlgebra.kernel ρ S))).val g v = _
  rw [mackeyGeometric_symm_eq_convolution, mackeyGeometric_symm_eq_convolution]
  change (kernelConvolution ρ ρ (MackeyAlgebra.kernel ρ T)
    (kernelConvolution ρ ρ (MackeyAlgebra.kernel ρ S) (inductionDelta ρ v))).val g = _
  rw [kernelConvolution_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  exact congrArg (fun K : MackeyKernel ρ ρ => K.val (x⁻¹ * g) v)
    (kernelOfIntertwiner_convolution ρ ρ (MackeyAlgebra.kernel ρ S))

end FiniteGeneralLinear
