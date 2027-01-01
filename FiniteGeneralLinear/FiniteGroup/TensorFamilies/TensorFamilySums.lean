module

public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorProduct

/-!
# Weighted group sums on external tensor products

## References

- Related tensor-family multiplicity sum: Carmon2023, Theorem 3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped TensorProduct

variable {k I : Type*} [CommRing k] [Fintype I] [DecidableEq I]
  {G V : I → Type*} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- A product weight makes the group sum factor as a tensor product of operators. -/
theorem externalTensorFamily_weighted_sum (ρ : ∀ i, Representation k (G i) (V i))
    (f : ∀ i, G i → k) :
    (∑ g : ∀ i, G i, (∏ i, f i (g i)) • externalTensorFamily ρ g) =
      PiTensorProduct.map (fun i => ∑ g : G i, f i g • ρ i g) := by
  classical
  have he := (PiTensorProduct.mapMultilinear k V V).map_sum (fun i g => f i g • ρ i g)
  refine Eq.trans ?_ he.symm
  apply Finset.sum_congr rfl
  intro g _
  exact ((PiTensorProduct.mapMultilinear k V V).map_smul_univ
    (fun i => f i (g i)) (fun i => ρ i (g i))).symm

/-- Scalar operators on the individual factors act by the product scalar. -/
theorem externalTensorFamily_weighted_sum_scalar (ρ : ∀ i, Representation k (G i) (V i))
    (f : ∀ i, G i → k) (c : I → k)
    (hc : ∀ i, (∑ g : G i, f i g • ρ i g) = c i • (1 : Module.End k (V i))) :
    (∑ g : ∀ i, G i, (∏ i, f i (g i)) • externalTensorFamily ρ g) =
      (∏ i, c i) • (1 : Module.End k (⨂[k] i, V i)) := by
  rw [externalTensorFamily_weighted_sum]
  simp_rw [hc]
  exact ((PiTensorProduct.mapMultilinear k V V).map_smul_univ c (fun _ => 1)).trans
    (congrArg ((∏ i, c i) • ·) PiTensorProduct.map_one)

end FiniteGeneralLinear
