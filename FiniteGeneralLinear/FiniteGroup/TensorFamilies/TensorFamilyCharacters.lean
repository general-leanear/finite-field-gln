module

public import FiniteGeneralLinear.FiniteGroup.TensorProducts.ExternalTensor
public import FiniteGeneralLinear.FiniteGroup.TensorFamilies.TensorFamilyIrreducible
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-!
# Characters and multiplicities of arbitrary external tensor products

The tensor-product basis gives the character formula for any finite family,
including the empty family. Intertwining dimensions then factor into a product.

## References

- Related tensor-family character formula: Carmon2023, Theorem 3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped BigOperators TensorProduct

variable {ι k : Type*} [Fintype ι] [Field k] {V W G : ι → Type*}
  [∀ i, Group (G i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, Module.Finite k (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] [∀ i, Module.Finite k (W i)]

/-- Trace is multiplicative for a finite family of tensor factors. -/
theorem trace_piTensorProduct_map (f : ∀ i, V i →ₗ[k] V i) :
    LinearMap.trace k (⨂[k] i, V i) (PiTensorProduct.map f) =
      ∏ i, LinearMap.trace k (V i) (f i) := by
  classical
  let b := fun i => Module.finBasis k (V i)
  rw [LinearMap.trace_eq_matrix_trace k (Basis.piTensorProduct b)]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    Basis.piTensorProduct_apply, PiTensorProduct.map_tprod,
    Basis.piTensorProduct_repr_tprod_apply]
  rw [← Fintype.prod_sum (fun i (j : Fin (Module.finrank k (V i))) =>
    (b i).repr (f i (b i j)) j)]
  apply Finset.prod_congr rfl
  intro i _
  rw [LinearMap.trace_eq_matrix_trace k (b i)]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]

/-- The character of an arbitrary external tensor product factors pointwise. -/
theorem externalTensorFamily_character (ρ : ∀ i, Representation k (G i) (V i)) (g : ∀ i, G i) :
    (externalTensorFamily ρ).character g = ∏ i, (ρ i).character (g i) :=
  trace_piTensorProduct_map (fun i => ρ i (g i))

/-- Multiplicativity of intertwining dimensions for a finite family of groups. -/
theorem finrank_externalTensorFamily_intertwining [∀ i, Finite (G i)] [CharZero k]
    (ρ : ∀ i, Representation k (G i) (V i)) (σ : ∀ i, Representation k (G i) (W i)) :
    Module.finrank k ((externalTensorFamily ρ).IntertwiningMap (externalTensorFamily σ)) =
      ∏ i, Module.finrank k ((ρ i).IntertwiningMap (σ i)) := by
  classical
  let := fun i => Fintype.ofFinite (G i)
  let : Invertible (Nat.card (∀ i, G i) : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let := fun i => invertibleOfNonzero (Nat.cast_ne_zero.mpr
    (show Nat.card (G i) ≠ 0 from Nat.card_pos.ne') : (Nat.card (G i) : k) ≠ 0)
  apply Nat.cast_injective (R := k)
  rw [Nat.cast_prod, ← Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
  simp_rw [externalTensorFamily_character, Pi.inv_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (g : G i) => (σ i).character g * (ρ i).character g⁻¹)]
  have hcard : (Nat.card (∀ i, G i) : k) = ∏ i, (Nat.card (G i) : k) := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_pi, Nat.cast_prod]
  rw [hcard, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact Representation.card_inv_mul_sum_char_mul_char_eq_finrank (ρ i) (σ i)

end FiniteGeneralLinear
