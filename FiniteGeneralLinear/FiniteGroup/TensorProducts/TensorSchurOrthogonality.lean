module

public import FiniteGeneralLinear.FiniteGroup.Characters.MatrixCoefficientOrthogonality
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The tensor form of Schur orthogonality

The inverse-action sum on two copies of an irreducible representation is
the tensor swap multiplied by the group order divided by the degree.
This is the operator calculation in the quadratic Hecke
relation.

## References

- Carmon2023, proof of Theorem 5.22, equation (5.8).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped TensorProduct

variable {K G V : Type*} [Field K] [Group G] [Fintype G]
  [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- Contract the first tensor position against a linear functional. -/
def tensorToDualHom : V ⊗[K] V ≃ₗ[K] Module.Dual K V →ₗ[K] V :=
  (TensorProduct.congr (Module.evalEquiv K V) (LinearEquiv.refl K V)).trans
    (dualTensorHomEquiv K (Module.Dual K V) V)

@[simp] theorem tensorToDualHom_tmul (v w : V) (φ : Module.Dual K V) :
    tensorToDualHom (v ⊗ₜ[K] w) φ = φ v • w := by
  simp [tensorToDualHom]

variable [CharZero K] [IsAlgClosed K]

/-- The inverse tensor average is the normalized swap operator. -/
theorem sum_tensor_inv_eq_smul_comm (ρ : Representation K G V)
    [Representation.IsIrreducible ρ] :
    (∑ g : G, TensorProduct.map (ρ g⁻¹) (ρ g)) =
      ((Fintype.card G : K) / (Module.finrank K V : K)) •
        (TensorProduct.comm K V V).toLinearMap := by
  apply TensorProduct.ext
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro w
  change (∑ g : G, TensorProduct.map (ρ g⁻¹) (ρ g)) (v ⊗ₜ[K] w) =
    (((Fintype.card G : K) / (Module.finrank K V : K)) •
      (TensorProduct.comm K V V).toLinearMap) (v ⊗ₜ[K] w)
  apply (tensorToDualHom (K := K) (V := V)).injective
  apply LinearMap.ext
  intro φ
  have he := congrArg (fun A : Module.End K V => A v)
    (conjugationSum_eq_scalar ρ (φ.smulRight w))
  simp only [conjugationSum_toLinearMap, LinearMap.sum_apply, mul_apply_eq_comp,
    LinearMap.smulRight_apply, map_smul, LinearMap.trace_smulRight,
    LinearMap.smul_apply, one_apply_eq_self] at he
  simpa only [LinearMap.sum_apply, TensorProduct.map_tmul, map_sum,
    LinearMap.sum_apply, tensorToDualHom_tmul, LinearMap.smul_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, map_smul, smul_smul] using he

end FiniteGeneralLinear
