module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.Algebra.Module.Submodule.Lattice

/-!
# A zero row after an invertible change of coordinates
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

/-- Every singular square matrix acquires a zero row after an invertible row operation.

Reference: Related singular-matrix reduction in Math738Lectures, Chapter 5, §5.1;
CarmonZelingher2026, §3.1.2, proof of Theorem 3.3.
-/
theorem exists_unit_mul_zero_row (X : Matrix ι ι F) (hX : ¬ IsUnit X) :
    ∃ (S : Matrix.GeneralLinearGroup ι F) (i : ι), ∀ j, (S.val * X) i j = 0 := by
  classical
  have hk : LinearMap.ker X.vecMulLinear ≠ ⊥ := by
    intro h
    exact hX (Matrix.vecMul_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp h))
  obtain ⟨v, hv, hv0⟩ := (LinearMap.ker X.vecMulLinear).ne_bot_iff.mp hk
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv0 (funext h)
  have hs : (∑ j, v j • (1 : Matrix ι ι F) j) = v := by
    ext j
    simp [Matrix.one_apply, Pi.smul_apply, smul_eq_mul]
  have hd : ((1 : Matrix ι ι F).updateRow i v).det = v i := by
    simpa only [hs, Matrix.det_one, smul_eq_mul, mul_one] using
      Matrix.det_updateRow_sum (1 : Matrix ι ι F) i v
  let S := Matrix.GeneralLinearGroup.mkOfDetNeZero ((1 : Matrix ι ι F).updateRow i v)
    (hd.trans_ne hi)
  refine ⟨S, i, fun j => ?_⟩
  have he := congrFun (show X.vecMulLinear v = 0 from hv) j
  simpa [S, Matrix.mul_apply, Matrix.vecMul, dotProduct] using he

end FiniteGeneralLinear
