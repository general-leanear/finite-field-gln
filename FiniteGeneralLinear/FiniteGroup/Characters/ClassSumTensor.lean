module

public import FiniteGeneralLinear.FiniteGroup.Characters.ClassSum
public import FiniteGeneralLinear.FiniteGroup.TensorFamilies.TensorFamilyCharacters

/-! # Class-sum scalars on external tensor products

A product kernel on a product of finite groups has the product scalar on
an external tensor product. This includes empty families and does not
require irreducibility or conjugation invariance of the kernels.

## References

- Related tensor and class-sum operations: Carmon2023, §3.1,
Propositions 3.2–3.4;
  Math738Lectures, Chapter 5, “Non-abelian Gauss sums.”
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped TensorProduct

variable {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k]
  {G V : ι → Type*} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, Module.Finite k (V i)]

/-- The class-sum scalar of an external tensor family factors for a product of weights. -/
theorem classSumScalar_tensorFamily (ρ : ∀ i, Representation k (G i) (V i))
    (f : ∀ i, G i → k) :
    classSumScalar (externalTensorFamily ρ) (fun g => ∏ i, f i (g i)) =
      ∏ i, classSumScalar (ρ i) (f i) := by
  classical
  have hd : Module.finrank k (⨂[k] i, V i) = ∏ i, Module.finrank k (V i) := by
    rw [Module.finrank_eq_card_basis
      (Basis.piTensorProduct (fun i => Module.finBasis k (V i)))]
    simp [Fintype.card_pi]
  unfold classSumScalar
  simp_rw [externalTensorFamily_character]
  rw [hd, Nat.cast_prod, ← Finset.prod_inv_distrib]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (g : G i) => f i g * (ρ i).character g)]
  exact (Finset.prod_mul_distrib).symm

end FiniteGeneralLinear
