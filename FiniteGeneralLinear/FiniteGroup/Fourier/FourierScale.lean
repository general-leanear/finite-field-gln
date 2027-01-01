module

public import FiniteGeneralLinear.FiniteGroup.Fourier.VectorFourier

/-! # Multiplicativity of finite Fourier normalizations

## References

- Math738Lectures, Chapter 2, “Fourier transform for finite fields”;
Carmon2023, §2.1,
  character-space preliminaries.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F I J K : Type*} [Field F] [Fintype F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

theorem vectorFourierScale_of_card_add
    (h : Fintype.card I = Fintype.card J + Fintype.card K) :
    vectorFourierScale F I = vectorFourierScale F J * vectorFourierScale F K := by
  rw [vectorFourierScale_eq_rpow, vectorFourierScale_eq_rpow, vectorFourierScale_eq_rpow,
    ← Complex.ofReal_mul, ← Real.rpow_add (Nat.cast_pos.mpr Fintype.card_pos)]
  congr 2
  rw [h, Nat.cast_add]
  ring

theorem vectorFourierScale_columns_succ (m j : ℕ) :
    vectorFourierScale F (Fin m × Fin (j + 1)) =
      vectorFourierScale F (Fin m × Fin j) * vectorFourierScale F (Fin m) := by
  apply vectorFourierScale_of_card_add
  simp [Fintype.card_prod, Nat.mul_add]

theorem vectorFourierScale_rows_succ (m t : ℕ) :
    vectorFourierScale F (Fin (t + 1) × Fin m) =
      vectorFourierScale F (Fin t × Fin m) * vectorFourierScale F (Fin m) := by
  apply vectorFourierScale_of_card_add
  simp [Fintype.card_prod, Nat.add_mul]

end FiniteGeneralLinear
