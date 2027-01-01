module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Normed.Ring.Finite
public import Mathlib.Analysis.Complex.Basic

/-! # Complex conjugation of finite additive characters -/

@[expose] public section

namespace FiniteGeneralLinear

/-- A finite additive character takes values on the unit circle.

Reference: Related character-orbit action: Math738Lectures, Chapter 2, “Harmonic analysis for
finite groups”; Math738Lectures, Chapter 2, “Harmonic analysis for finite groups.”
-/
theorem addChar_conj {A : Type*} [AddCommGroup A] [Finite A] (ψ : AddChar A ℂ) (x : A) :
    star (ψ x) = (-ψ) x := by
  exact (Complex.inv_eq_conj (ψ.norm_apply x)).symm.trans (AddChar.neg_apply' ψ x).symm

end FiniteGeneralLinear
