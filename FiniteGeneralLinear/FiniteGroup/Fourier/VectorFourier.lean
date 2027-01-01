module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic

/-! # Normalized Fourier inversion on a finite vector space

## References

- Math738Lectures, Chapter 2, “Harmonic analysis for finite groups” and “Fourier transform for
  finite fields”; Carmon2023, §2.1, character-space preliminaries.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F I : Type*} [Field F] [Fintype F] [Fintype I] [DecidableEq I]

/-- The character obtained by pairing with a fixed vector. -/
def dotProductCharacter (ψ : AddChar F ℂ) (x : I → F) : AddChar (I → F) ℂ where
  toFun y := ψ (dotProduct x y)
  map_zero_eq_one' := by simp
  map_add_eq_mul' y z := by rw [dotProduct_add, AddChar.map_add_eq_mul]

omit [Fintype F] [DecidableEq I] in
@[simp] theorem dotProductCharacter_apply (ψ : AddChar F ℂ) (x y : I → F) :
    dotProductCharacter ψ x y = ψ (dotProduct x y) := rfl

omit [Fintype F] [DecidableEq I] in
theorem dotProductCharacter_eq_zero_iff (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) (x : I → F) :
    dotProductCharacter ψ x = 0 ↔ x = 0 := by
  classical
  constructor
  · intro he
    by_contra hx
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by simpa only [funext_iff, Pi.zero_apply, not_forall] using hx
    obtain ⟨a, ha⟩ := AddChar.ne_one_iff.mp hψ
    have hh := DFunLike.congr_fun he (Pi.single i (a / x i))
    apply ha
    simpa [dotProductCharacter, dotProduct, Pi.single_apply, mul_div_cancel₀ _ hi] using hh
  · rintro rfl
    ext y
    simp [dotProductCharacter]

open Classical in
/-- Orthogonality for the standard dot product. -/
theorem sum_dotProduct_character (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) (x : I → F) :
    (∑ y : I → F, ψ (dotProduct x y)) =
      if x = 0 then (Fintype.card (I → F) : ℂ) else 0 := by
  classical
  simpa only [dotProductCharacter_eq_zero_iff ψ hψ, dotProductCharacter_apply] using
    AddChar.sum_eq_ite (dotProductCharacter ψ x)

/-- Reciprocal square root of the number of vectors. -/
def vectorFourierScale (F I : Type*) [Fintype F] [Fintype I] [DecidableEq I] : ℂ :=
  ((Real.sqrt (Fintype.card (I → F)) : ℝ) : ℂ)⁻¹

omit [Field F] in
theorem vectorFourierScale_eq_rpow :
    vectorFourierScale F I =
      (((Fintype.card F : ℝ) ^ (-((Fintype.card I : ℝ)) / 2)) : ℝ) := by
  unfold vectorFourierScale
  rw [Fintype.card_fun, Nat.cast_pow, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast_mul (Nat.cast_nonneg _), ← Complex.ofReal_inv,
    ← Real.rpow_neg (Nat.cast_nonneg _)]
  congr 2
  ring

theorem vectorFourierScale_ne_zero : vectorFourierScale F I ≠ 0 := by
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr
    (ne_of_gt (Real.sqrt_pos.2 (Nat.cast_pos.mpr Fintype.card_pos))))

theorem vectorFourierScale_sq_mul_card :
    vectorFourierScale F I * vectorFourierScale F I * (Fintype.card (I → F) : ℂ) = 1 := by
  have hs : ((Real.sqrt (Fintype.card (I → F)) : ℝ) : ℂ) ^ 2 =
      (Fintype.card (I → F) : ℂ) := by
    norm_cast
    exact Real.sq_sqrt (Nat.cast_nonneg _)
  unfold vectorFourierScale
  rw [← hs]
  have hn : ((Real.sqrt (Fintype.card (I → F)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (ne_of_gt (Real.sqrt_pos.2 (Nat.cast_pos.mpr Fintype.card_pos)))
  field_simp

/-- The unnormalized finite-vector Fourier transform. -/
def rawVectorFourier (ψ : AddChar F ℂ) : ((I → F) → ℂ) →ₗ[ℂ] ((I → F) → ℂ) where
  toFun f x := ∑ y, ψ (dotProduct x y) * f y
  map_add' f g := by ext x; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by ext x; simp [Finset.mul_sum, mul_left_comm]

/-- Fourier transform with the self-dual normalization `q^(-dim/2)`. -/
def vectorFourier (ψ : AddChar F ℂ) : ((I → F) → ℂ) →ₗ[ℂ] ((I → F) → ℂ) :=
  vectorFourierScale F I • rawVectorFourier ψ

@[simp] theorem vectorFourier_apply (ψ : AddChar F ℂ) (f : (I → F) → ℂ) (x) :
    vectorFourier ψ f x = vectorFourierScale F I * ∑ y, ψ (dotProduct x y) * f y := rfl

theorem vectorFourier_twice (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (f : (I → F) → ℂ) (x : I → F) :
    vectorFourier ψ (vectorFourier ψ f) x = f (-x) := by
  classical
  have hs : rawVectorFourier ψ (rawVectorFourier ψ f) x =
      (Fintype.card (I → F) : ℂ) * f (-x) := by
    change (∑ y, ψ (dotProduct x y) * ∑ z, ψ (dotProduct y z) * f z) = _
    simp only [Finset.mul_sum]
    calc
      _ = ∑ z, (∑ y, ψ (dotProduct (x + z) y)) * f z := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro z _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro y _
        rw [add_dotProduct, AddChar.map_add_eq_mul, dotProduct_comm z y, mul_assoc]
      _ = _ := by
        simp_rw [sum_dotProduct_character ψ hψ]
        have hz (z : I → F) : x + z = 0 ↔ z = -x :=
          ⟨eq_neg_of_add_eq_zero_right, fun he => by rw [he, add_neg_cancel]⟩
        simp [hz]
  change vectorFourierScale F I *
    rawVectorFourier ψ (vectorFourierScale F I • rawVectorFourier ψ f) x = _
  rw [map_smul]
  change vectorFourierScale F I *
    (vectorFourierScale F I * rawVectorFourier ψ (rawVectorFourier ψ f) x) = _
  rw [hs]
  rw [← mul_assoc, ← mul_assoc, vectorFourierScale_sq_mul_card, one_mul]

theorem vectorFourier_neg_character (ψ : AddChar F ℂ) (f : (I → F) → ℂ) (x) :
    vectorFourier (-ψ) f x = vectorFourier ψ f (-x) := by
  simp only [vectorFourier_apply, AddChar.neg_apply, neg_dotProduct]

theorem vectorFourier_inverse (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) (f : (I → F) → ℂ) :
    vectorFourier (-ψ) (vectorFourier ψ f) = f := by
  ext x
  rw [vectorFourier_neg_character, vectorFourier_twice ψ hψ, neg_neg]

/-- The normalized Fourier transform as a linear equivalence, with inverse given by the negative
additive character. -/
def vectorFourierEquiv (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) :
    ((I → F) → ℂ) ≃ₗ[ℂ] ((I → F) → ℂ) where
  toLinearMap := vectorFourier ψ
  invFun := vectorFourier (-ψ)
  left_inv := vectorFourier_inverse ψ hψ
  right_inv f := by simpa using vectorFourier_inverse (-ψ) (neg_ne_zero.mpr hψ) f

open Classical in
/-- Transforming a point mass gives its additive-character wave. -/
theorem vectorFourier_delta (ψ : AddChar F ℂ) (y x : I → F) :
    vectorFourier ψ (Pi.single y 1) x = vectorFourierScale F I * ψ (dotProduct x y) := by
  classical
  simp [vectorFourier_apply, Pi.single_apply]

end FiniteGeneralLinear
