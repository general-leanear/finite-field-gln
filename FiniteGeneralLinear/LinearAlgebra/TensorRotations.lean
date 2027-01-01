module

public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-! # Adjacent swaps and cyclic rotation of three tensor factors

## References

- Related tensor reordering in SoudryZelingher2023, §3C, proof of Theorem 3.9 (multiplicativity of
  the Shahidi factor); Math738Lectures, Chapter 8, proof of the multiplicativity
  theorem.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped TensorProduct

variable (k A B C : Type*) [CommRing k]
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup C] [Module k C]

/-- Exchange the last two factors in a threefold tensor product, retaining left-associated
parentheses. -/
def tensorSwapLast : (A ⊗[k] B) ⊗[k] C →ₗ[k] (A ⊗[k] C) ⊗[k] B :=
  (TensorProduct.assoc k A C B).symm.toLinearMap.comp
    ((TensorProduct.map LinearMap.id (TensorProduct.comm k B C).toLinearMap).comp
      (TensorProduct.assoc k A B C).toLinearMap)

/-- Exchange the first two factors in a left-associated threefold tensor product. -/
def tensorSwapFirst : (A ⊗[k] B) ⊗[k] C →ₗ[k] (B ⊗[k] A) ⊗[k] C :=
  TensorProduct.map (TensorProduct.comm k A B).toLinearMap LinearMap.id

/-- Move the last tensor factor to the front, retaining left-associated parentheses. -/
def tensorRotate : (A ⊗[k] B) ⊗[k] C →ₗ[k] (C ⊗[k] A) ⊗[k] B :=
  (TensorProduct.assoc k C A B).symm.toLinearMap.comp
    (TensorProduct.comm k (A ⊗[k] B) C).toLinearMap

@[simp] theorem tensorSwapLast_tmul (a : A) (b : B) (c : C) :
    tensorSwapLast k A B C ((a ⊗ₜ[k] b) ⊗ₜ[k] c) = (a ⊗ₜ[k] c) ⊗ₜ[k] b := rfl

@[simp] theorem tensorSwapFirst_tmul (a : A) (b : B) (c : C) :
    tensorSwapFirst k A B C ((a ⊗ₜ[k] b) ⊗ₜ[k] c) = (b ⊗ₜ[k] a) ⊗ₜ[k] c := rfl

@[simp] theorem tensorRotate_tmul (a : A) (b : B) (c : C) :
    tensorRotate k A B C ((a ⊗ₜ[k] b) ⊗ₜ[k] c) = (c ⊗ₜ[k] a) ⊗ₜ[k] b := rfl

theorem tensorSwapFirst_tensorSwapLast (v : (A ⊗[k] B) ⊗[k] C) :
    tensorSwapFirst k A C B (tensorSwapLast k A B C v) = tensorRotate k A B C v := by
  induction v using TensorProduct.inductionOn with
  | tmul x c =>
    induction x using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

end FiniteGeneralLinear
