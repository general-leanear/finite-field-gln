module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Elementary sums of additive characters

## References

- Math738Lectures, Chapter 2, “Fourier transform for finite fields.”
-/

@[expose] public section

namespace FiniteGeneralLinear

/-- An additive character takes a finite sum to the corresponding product. -/
theorem addChar_sum {A R I : Type*} [AddCommMonoid A] [CommMonoid R]
    (ψ : AddChar A R) (f : I → A) (s : Finset I) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, AddChar.map_add_eq_mul, ih]

/-- A nontrivial additive character sums to `-1` on the nonzero elements of a finite field. -/
theorem sum_addChar_units {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) : (∑ u : Fˣ, ψ u.val) = -1 := by
  have he : (∑ u : Fˣ, ψ u.val) = ∑ x ∈ Finset.univ.erase 0, ψ x := by
    rw [Finset.sum_subtype (p := fun x : F => x ≠ 0) _ (by simp) ψ]
    exact Equiv.sum_comp unitsEquivNeZero (fun x => ψ x.val)
  have hs := Finset.sum_erase_add (Finset.univ : Finset F) ψ (Finset.mem_univ 0)
  rw [← he, AddChar.map_zero_eq_one, AddChar.sum_eq_ite, ite_eq_right hψ] at hs
  exact add_eq_zero_iff_eq_neg.mp hs

end FiniteGeneralLinear
