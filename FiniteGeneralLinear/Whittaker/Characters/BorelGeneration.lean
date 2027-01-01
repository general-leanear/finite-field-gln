module

public import FiniteGeneralLinear.Whittaker.Characters.GeneralLinearCharacters
public import FiniteGeneralLinear.Whittaker.Classification.ParabolicSupport

/-! # The normal closure of the Borel subgroup

Diagonal matrices and the conjugates of upper root groups generate `GLₙ`.
This also covers `GL₂(𝔽₂)`, where a general character need not factor
through the determinant.

## References

- Related Bruhat and root-subgroup support: Carmon2023, §3.12,
Theorem 3.12, and §4.1;
  Math738Lectures, Lemma 6.3.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F A : Type*} [Field F] [Group A] {n : ℕ}

theorem permutationMatrix_rootUnit_conjugate (p : Equiv.Perm (Fin n))
    (i j : Fin n) (hij : i ≠ j) (t : F) :
    permutationMatrix p * RootPattern.rootUnit i j hij t * (permutationMatrix p)⁻¹ =
      RootPattern.rootUnit (p i) (p j) (fun h => hij (p.injective h)) t := by
  apply Units.ext
  change (permutationMatrix p).val * (RootPattern.rootUnit i j hij t).val *
      ((permutationMatrix p)⁻¹).val = _
  rw [← map_inv permutationMatrix, permutationMatrix_conjugate]
  ext a b
  simp only [Matrix.submatrix_apply, RootPattern.rootUnit_entry]
  simp only [← Equiv.eq_symm_apply, p.symm.injective.eq_iff]

theorem generalLinearHom_eq_one_of_borel (χ : GeneralLinear n F →* A)
    (hχ : ∀ g ∈ borel n, χ g = 1) : χ = 1 := by
  apply generalLinearHom_ext_diagonal_roots
  · intro d
    exact hχ _ (diagonalUnit_mem_parabolic (Composition.ones n) d)
  · intro i j hij t
    change χ (RootPattern.rootUnit i j hij t) = 1
    have hu (a b : Fin n) (hab : a < b) :
        χ (RootPattern.rootUnit a b (ne_of_lt hab) t) = 1 :=
      hχ _ (upperUnipotent_le_parabolic (Composition.ones n)
        (rootElement a b hab t).property)
    by_cases h : i < j
    · exact hu i j h
    · have hji : j < i := lt_of_le_of_ne (le_of_not_gt h) hij.symm
      have he := congrArg χ (permutationMatrix_rootUnit_conjugate
        (Equiv.swap i j) j i (ne_of_lt hji) t)
      simpa only [map_mul, map_inv, hu j i hji, mul_one, mul_inv_cancel,
        Equiv.swap_apply_right, Equiv.swap_apply_left] using he.symm

end FiniteGeneralLinear.Whittaker
