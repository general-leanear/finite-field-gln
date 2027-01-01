module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Orthogonality for the matrix trace pairing

The rectangular version is also used when summing over the unipotent radical
of a two-block parabolic.

## References

- Related matrix Fourier-transform pairing and orthogonality: Math738Lectures, Chapter 5, §“Zeta
  integrals”; Roditty2010, §4.1, pp. 13–14.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.LinearAlgebra

variable {F m n : Type*} [Field F] [Fintype m] [Fintype n]

/-- The additive character obtained by pairing with a fixed matrix. -/
def tracePairCharacter (ψ : AddChar F ℂ) (X : Matrix m n F) :
    AddChar (Matrix n m F) ℂ where
  toFun Y := ψ (Matrix.trace (X * Y))
  map_zero_eq_one' := by simp
  map_add_eq_mul' Y Z := by
    simp [Matrix.mul_add, Matrix.trace_add, AddChar.map_add_eq_mul]

/-- The trace-pairing character evaluates as ψ(tr(XY)). -/
@[simp]
theorem tracePairCharacter_apply (ψ : AddChar F ℂ) (X : Matrix m n F)
    (Y : Matrix n m F) : tracePairCharacter ψ X Y = ψ (Matrix.trace (X * Y)) := rfl

/-- A nontrivial field character detects every nonzero matrix. -/
theorem tracePairCharacter_eq_zero_iff (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (X : Matrix m n F) : tracePairCharacter ψ X = 0 ↔ X = 0 := by
  classical
  constructor
  · intro h
    by_contra hX
    obtain ⟨i, j, hij⟩ : ∃ i j, X i j ≠ 0 := by
      by_contra! hall
      exact hX (Matrix.ext hall)
    obtain ⟨t, ht⟩ := AddChar.ne_one_iff.mp hψ
    have he := DFunLike.congr_fun h (Matrix.single j i (t / X i j))
    have hp : Matrix.trace (X * Matrix.single j i (t / X i j)) = t := by
      rw [Matrix.trace_mul_comm, Matrix.trace_single_mul, smul_eq_mul,
        div_mul_cancel₀ _ hij]
    exact ht (by simpa only [tracePairCharacter_apply, hp, AddChar.zero_apply] using he)
  · rintro rfl
    ext Y
    simp [tracePairCharacter]

/-- Orthogonality of the rectangular matrix trace pairing. -/
theorem sum_trace_character [Fintype F] [DecidableEq F] [DecidableEq m] [DecidableEq n]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) (X : Matrix m n F) :
    (∑ Y : Matrix n m F, ψ (Matrix.trace (X * Y))) =
      if X = 0 then (Fintype.card (Matrix n m F) : ℂ) else 0 := by
  classical
  simpa only [tracePairCharacter_apply, tracePairCharacter_eq_zero_iff ψ hψ] using
    AddChar.sum_eq_ite (tracePairCharacter ψ X)

end FiniteGeneralLinear.LinearAlgebra
