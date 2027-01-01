module

public import FiniteGeneralLinear.FiniteGroup.Representations.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# External tensor products

Tensor products of representations of separate groups, for two factors or an
arbitrary family. These definitions do not require the groups to be finite.
-/

@[expose] public section

namespace FiniteGeneralLinear

open scoped TensorProduct

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- The binary external tensor product of representations. -/
noncomputable def externalTensor {G H W : Type*} [Group G] [Group H]
    [AddCommGroup W] [Module k W]
    (ρ : Representation k G V) (τ : Representation k H W) :
    Representation k (G × H) (V ⊗[k] W) :=
  Representation.tprod (ρ.comp (MonoidHom.fst G H)) (τ.comp (MonoidHom.snd G H))

/-- The external tensor product of an arbitrary family of representations. -/
noncomputable def externalTensorFamily {ι : Type*} {G W : ι → Type*}
    [∀ i, Group (G i)] [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    (ρ : ∀ i, Representation k (G i) (W i)) :
    Representation k (∀ i, G i) (⨂[k] i, W i) where
  toFun g := PiTensorProduct.map (fun i => ρ i (g i))
  map_one' := by simp
  map_mul' g h := by
    simp only [Pi.mul_apply, map_mul]
    exact PiTensorProduct.map_mul _ _

end FiniteGeneralLinear
