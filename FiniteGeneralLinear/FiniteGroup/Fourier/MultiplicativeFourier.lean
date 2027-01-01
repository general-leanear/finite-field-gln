module

public import FiniteGeneralLinear.FiniteGroup.Fourier.AbelianFourier

/-! # Scalar Fourier inversion over a finite multiplicative group

## References

- Math738Lectures, Chapter 2, “Fourier transform for finite fields” and Chapter 7, rank-one
  gamma-factor computations; Carmon2023, §2.1, character-space
  preliminaries.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {A : Type*} [CommGroup A] [Fintype A] [Fintype (Character ℂ A)]

open Classical in
/-- Summing all multiplicative characters gives the group order at the identity and zero
elsewhere. -/
theorem sum_complexCharacters (x : A) :
    (∑ α : Character ℂ A, (α x : ℂ)) = if x = 1 then (Fintype.card A : ℂ) else 0 := by
  rw [← Equiv.sum_comp multiplicativeCharacterEquiv]
  change (∑ ψ : AddChar (Additive A) ℂ, ψ (Additive.ofMul x)) = _
  simpa using AddChar.sum_apply_eq_ite (Additive.ofMul x)

/-- At the identity, either Fourier sign gives the same reconstruction formula. -/
theorem multiplicativeFourier_inversion_one (f : A → ℂ) :
    f 1 = (Fintype.card A : ℂ)⁻¹ *
      ∑ α : Character ℂ A, ∑ x : A, f x * (α x : ℂ) := by
  classical
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_complexCharacters]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hc : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-- Multiplicative Fourier inversion at an arbitrary group element. -/
theorem multiplicativeFourier_inversion (f : A → ℂ) (a : A) :
    f a = (Fintype.card A : ℂ)⁻¹ * ∑ α : Character ℂ A,
      (α a : ℂ)⁻¹ * ∑ x : A, f x * (α x : ℂ) := by
  classical
  have hf := multiplicativeFourier_inversion_one (fun x => f (x * a))
  rw [one_mul] at hf
  rw [hf]
  congr 1
  apply Finset.sum_congr rfl
  intro α _
  rw [← Equiv.sum_comp (Equiv.mulRight a) (fun x => f x * (α x : ℂ)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Equiv.coe_mulRight, map_mul, Units.val_mul]
  have ha : (α a : ℂ) ≠ 0 := (α a).ne_zero
  field_simp

end FiniteGeneralLinear
