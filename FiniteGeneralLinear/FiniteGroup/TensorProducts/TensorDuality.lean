module

public import FiniteGeneralLinear.FiniteGroup.TensorFamilies.TensorFamilyCharacters
public import FiniteGeneralLinear.FiniteGroup.Duality.DualFunctors
public import Mathlib.LinearAlgebra.PiTensorProduct.Dual

/-!
# External tensor products commute with contragredience

The finite tensor-product duality is equivariant by its evaluation formula
on pure tensors. This construction works in every coefficient
characteristic and does not require the groups to be finite.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {K I : Type*} [Field K] [Fintype I]
  {G V : I → Type*} [∀ i, Group (G i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)]

/-- Identify the dual of an external tensor product with the external tensor product of the
duals. -/
def externalTensorFamilyDualEquiv
    (π : ∀ i, Representation K (G i) (V i)) :
    (externalTensorFamily π).dual.Equiv (externalTensorFamily (fun i => (π i).dual)) := by
  refine (Representation.Equiv.mk (PiTensorProduct.dualDistribEquiv (R := K) (M := V)) ?_).symm
  intro g
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro φ
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  change PiTensorProduct.dualDistrib
      (PiTensorProduct.map (fun i => (π i).dual (g i)) (PiTensorProduct.tprod K φ))
      (PiTensorProduct.tprod K v) =
    PiTensorProduct.dualDistrib (PiTensorProduct.tprod K φ)
      (PiTensorProduct.map (fun i => π i (g⁻¹ i)) (PiTensorProduct.tprod K v))
  simp only [PiTensorProduct.map_tprod, PiTensorProduct.dualDistrib_apply,
    Representation.dual_apply, Module.Dual.transpose_apply, Pi.inv_apply, LinearMap.comp_apply]

end FiniteGeneralLinear
