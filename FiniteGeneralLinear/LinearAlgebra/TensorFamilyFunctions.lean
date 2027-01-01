module

public import Mathlib.LinearAlgebra.PiTensorProduct.Finsupp

/-!
# Tensor products of finite families of functions

The tensor product of finite function spaces is the space of functions on
the product of their index sets with values in the tensor product. This
uses mathlib's finitely supported-function equivalence and requires no
semisimplicity or restriction on coefficient characteristic.
-/

@[expose] public section

noncomputable section
namespace FiniteGeneralLinear
open scoped TensorProduct

variable (k : Type*) [Field k] {I : Type*} [Finite I] (Q V : I → Type*)
  [∀ i, Finite (Q i)] [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- The canonical pointwise equivalence for a finite tensor family of
finite function spaces. -/
def tensorFamilyFunctionsEquiv :
    (⨂[k] i, Q i → V i) ≃ₗ[k] ((∀ i, Q i) → ⨂[k] i, V i) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  exact (PiTensorProduct.congr (fun i => (Finsupp.linearEquivFunOnFinite k (V i) (Q i)).symm)).trans
    (PiTensorProduct.ofFinsuppEquiv.trans
      (Finsupp.linearEquivFunOnFinite k (⨂[k] i, V i) (∀ i, Q i)))

/-- On pure tensors the equivalence evaluates each factor pointwise. -/
theorem tensorFamilyFunctionsEquiv_tprod (f : ∀ i, Q i → V i) (q : ∀ i, Q i) :
    tensorFamilyFunctionsEquiv k Q V (PiTensorProduct.tprod k f) q =
      PiTensorProduct.tprod k (fun i => f i (q i)) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  simp [tensorFamilyFunctionsEquiv, PiTensorProduct.congr_tprod]

end FiniteGeneralLinear
