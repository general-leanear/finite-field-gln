module

public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorProduct
public import Mathlib.LinearAlgebra.PiTensorProduct.Dual

/-! # The product of a family of linear functionals

On a pure tensor the functional is the product of the factor values.
It is nonzero when every factor is nonzero, and its covariance under
external tensor products follows by multiplying the factor covariances.

## References

- Related product-group tensor functionals: Carmon2023, Theorem
3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped TensorProduct

variable {k I : Type*} [Field k] [Fintype I] {V : I → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- The tensor product of a finite family of linear functionals, acting on the corresponding
tensor product. -/
def tensorFamilyFunctional (φ : ∀ i, Module.Dual k (V i)) :
    Module.Dual k (⨂[k] i, V i) := PiTensorProduct.dualDistrib (PiTensorProduct.tprod k φ)

@[simp] theorem tensorFamilyFunctional_tprod (φ : ∀ i, Module.Dual k (V i)) (v : ∀ i, V i) :
    tensorFamilyFunctional φ (PiTensorProduct.tprod k v) = ∏ i, φ i (v i) :=
  PiTensorProduct.dualDistrib_apply φ v

theorem tensorFamilyFunctional_ne_zero (φ : ∀ i, Module.Dual k (V i))
    (hφ : ∀ i, φ i ≠ 0) : tensorFamilyFunctional φ ≠ 0 := by
  have he : ∀ i, ∃ v : V i, φ i v ≠ 0 := by
    intro i
    by_contra! hz
    exact hφ i (LinearMap.ext hz)
  choose v hv using he
  intro hz
  have he := congrArg (fun L : Module.Dual k (⨂[k] i, V i) => L (PiTensorProduct.tprod k v)) hz
  simp only [tensorFamilyFunctional_tprod, LinearMap.zero_apply] at he
  exact (Finset.prod_ne_zero_iff.mpr (fun i _ => hv i)) he

variable {G : I → Type*} [∀ i, Group (G i)]

theorem tensorFamilyFunctional_covariant (ρ : ∀ i, Representation k (G i) (V i))
    (φ : ∀ i, Module.Dual k (V i)) (g : ∀ i, G i) (a : I → k)
    (hc : ∀ i v, φ i (ρ i (g i) v) = a i * φ i v) (v : ⨂[k] i, V i) :
    tensorFamilyFunctional φ (externalTensorFamily ρ g v) =
      (∏ i, a i) * tensorFamilyFunctional φ v := by
  induction v using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    simp only [map_smul]
    change r * tensorFamilyFunctional φ (PiTensorProduct.map _ (PiTensorProduct.tprod k v)) = _
    rw [PiTensorProduct.map_tprod]
    simp only [tensorFamilyFunctional_tprod, hc, Finset.prod_mul_distrib, smul_eq_mul]
    ring
  | add v w hv hw => simp only [map_add, hv, hw, mul_add]

end FiniteGeneralLinear

namespace FiniteGeneralLinear

open scoped TensorProduct

variable {K : Type*} [Field K] {V : Fin 2 → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  {G : Fin 2 → Type*} [∀ i, Group (G i)]

/-- Expanding two functional averages gives the corresponding tensor average. -/
theorem tensorFamilyFunctional_two_sums
    {A B : Type*} [Fintype A] [Fintype B]
    (ρ : ∀ i, Representation K (G i) (V i))
    (ℓ φ : ∀ i, Module.Dual K (V i)) (g₀ : A → G 0) (g₁ : B → G 1)
    (h₀ : ∀ w, ℓ 0 w = ∑ x, φ 0 (ρ 0 (g₀ x) w))
    (h₁ : ∀ w, ℓ 1 w = ∑ y, φ 1 (ρ 1 (g₁ y) w)) (v : ⨂[K] i, V i) :
    tensorFamilyFunctional ℓ v = ∑ x, ∑ y,
      tensorFamilyFunctional φ
        (externalTensorFamily ρ ((piFinTwoEquiv _).symm (g₀ x, g₁ y)) v) := by
  induction v using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    simp only [externalTensorFamily, MonoidHom.coe_mk, OneHom.coe_mk,
      map_smul, PiTensorProduct.map_tprod, tensorFamilyFunctional_tprod,
      Fin.prod_univ_two, piFinTwoEquiv_symm_apply, Fin.cons_zero,
      Fin.cons_one, h₀, h₁, smul_eq_mul]
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  | add v w hv hw =>
    simp only [map_add, hv, hw, Finset.sum_add_distrib]

end FiniteGeneralLinear
