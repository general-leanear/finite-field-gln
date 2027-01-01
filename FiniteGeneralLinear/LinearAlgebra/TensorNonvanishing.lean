module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Nonvanishing of pure tensors over a field

## References

- Related tensor-product realization in Carmon2023, Chapter 3,
Proposition 3.2; Math738Lectures,
  Chapter 4, “Parabolic induction.”
-/

@[expose] public section

namespace FiniteGeneralLinear

open scoped TensorProduct

variable {k V W : Type*} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- A pure tensor of two nonzero vectors over a field is nonzero. -/
theorem pureTensor_ne_zero {v : V} {w : W} (hv : v ≠ 0) (hw : w ≠ 0) :
    v ⊗ₜ[k] w ≠ 0 := by
  intro he
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one k hv
  have h := congrArg (fun z => TensorProduct.lid k W (TensorProduct.map ℓ LinearMap.id z)) he
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul,
    hℓ, one_smul, map_zero] at h
  exact hw h

end FiniteGeneralLinear
