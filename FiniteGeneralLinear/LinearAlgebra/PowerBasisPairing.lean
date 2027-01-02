module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Tactic

/-!
# A perfect pairing on an algebra with a power basis

The coefficient of the highest basis power in a product defines a nondegenerate
bilinear form. This works for nonreduced polynomial quotients as well as fields.

## References

- Related linear-algebra argument for induction commutativity:
Carmon2023, Chapter 3, Proposition
  3.4.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open LinearMap (BilinForm)
open Module

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- The coefficient of the last power in a power basis, or zero in dimension zero. -/
def powerBasisTop (b : PowerBasis K A) : A →ₗ[K] K :=
  if h : 0 < b.dim then b.basis.coord ⟨b.dim - 1, Nat.sub_lt h (by decide)⟩ else 0

/-- The multiplication pairing attached to the top coefficient. -/
def powerBasisPairing (b : PowerBasis K A) : BilinForm K A :=
  (LinearMap.mul K A).compr₂ (powerBasisTop b)

theorem powerBasisTop_pow (b : PowerBasis K A) (m : ℕ) (hm : m < b.dim) :
    powerBasisTop b (b.gen ^ m) = if m = b.dim - 1 then 1 else 0 := by
  classical
  have hd : 0 < b.dim := Nat.zero_lt_of_lt hm
  unfold powerBasisTop
  rw [dite_eq_left hd]
  change b.basis.repr (b.gen ^ m) _ = _
  rw [← b.basis_eq_pow ⟨m, hm⟩, Basis.repr_self]
  simp only [Finsupp.single_apply, Fin.ext_iff, eq_comm]

theorem powerBasisPairing_nondegenerate (b : PowerBasis K A) :
    (powerBasisPairing b).Nondegenerate := by
  classical
  let M := BilinForm.toMatrix b.basis (powerBasisPairing b)
  let N := M.submatrix id Fin.rev
  have he (i j : Fin b.dim) :
      N i j = powerBasisTop b (b.gen ^ (i.val + (Fin.rev j).val)) := by
    change (BilinForm.toMatrix b.basis (powerBasisPairing b)) i (Fin.rev j) = _
    rw [BilinForm.toMatrix_apply]
    change powerBasisTop b (b.basis i * b.basis (Fin.rev j)) = _
    rw [b.basis_eq_pow, b.basis_eq_pow, pow_add]
  have htri : N.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    rw [he, powerBasisTop_pow]
    · simp only [Fin.val_rev]
      rw [ite_eq_right (by have hi := i.isLt; have hj := j.isLt; omega)]
    · simp only [Fin.val_rev]
      have hi := i.isLt
      have hj := j.isLt
      omega
  have hdiag (i : Fin b.dim) : N i i = 1 := by
    rw [he, powerBasisTop_pow]
    · simp only [Fin.val_rev]
      rw [ite_eq_left (by have hi := i.isLt; omega)]
    · simp only [Fin.val_rev]
      have hi := i.isLt
      omega
  have hdet : N.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ htri]
    simp only [hdiag, Finset.prod_const_one]
  apply (BilinForm.nondegenerate_iff_det_ne_zero b.basis).mpr
  change M.det ≠ 0
  intro hz
  have hp := Matrix.det_permute' (Fin.revPerm : Equiv.Perm (Fin b.dim)) M
  change N.det = _ at hp
  rw [hdet, hz, mul_zero] at hp
  exact one_ne_zero hp

/-- Multiplication by any algebra element is self-adjoint for this pairing. -/
theorem powerBasisPairing_balanced (b : PowerBasis K A) (a x y : A) :
    powerBasisPairing b (a * x) y = powerBasisPairing b x (a * y) := by
  change powerBasisTop b ((a * x) * y) = powerBasisTop b (x * (a * y))
  congr 1
  ring

end FiniteGeneralLinear
