module

public import FiniteGeneralLinear.Whittaker.Patterns.PatternAveraging
public import FiniteGeneralLinear.Whittaker.Models.Scaling
public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.SubgroupAveraging

/-! # Diagonal normalization of pattern subgroups and their sums

Every invertible diagonal matrix preserves every root pattern. In
particular it commutes with the unnormalized average over the subgroup
`Y` used to construct a Shalika vector.

## References

- Related scaling of radical characters: Carmon2023, §4.1.1;
Math738Lectures, Exercise
  7.2.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.RootPattern

variable {F : Type*} [Field F] [Finite F] {n : ℕ} (P : RootPattern n)

theorem diagonalUnit_conjugate_mem (d : Fin n → Fˣ) (u : P.subgroup (F := F)) :
    (Whittaker.diagonalUnit d)⁻¹ * u.val * Whittaker.diagonalUnit d ∈ P.subgroup := by
  apply (P.mem_subgroup _).mpr
  intro i j hij
  rw [Whittaker.diagonalUnit_conjugate_entry,
    (P.mem_subgroup u.val).mp u.property i j hij]
  by_cases he : i = j
  · subst j
    simp only [ite_true, mul_one, inv_mul_cancel₀ (d i).ne_zero]
  · simp only [ite_eq_right he, mul_zero, zero_mul]

/-- Conjugate the pattern subgroup by a diagonal matrix, sending `u` to `d⁻¹ u d`. -/
def diagonalConjugation (d : Fin n → Fˣ) : P.subgroup (F := F) ≃* P.subgroup (F := F) where
  toFun u := ⟨(Whittaker.diagonalUnit d)⁻¹ * u.val * Whittaker.diagonalUnit d,
    P.diagonalUnit_conjugate_mem d u⟩
  invFun u := ⟨Whittaker.diagonalUnit d * u.val * (Whittaker.diagonalUnit d)⁻¹, by
    have hd : Whittaker.diagonalUnit (fun i => (d i)⁻¹) =
        (Whittaker.diagonalUnit d)⁻¹ := by apply Units.ext; rfl
    have he := P.diagonalUnit_conjugate_mem (fun i => (d i)⁻¹) u
    simpa only [hd, inv_inv] using he⟩
  left_inv u := by apply Subtype.ext; simp [mul_assoc]
  right_inv u := by apply Subtype.ext; simp [mul_assoc]
  map_mul' u v := by apply Subtype.ext; simp [mul_assoc]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem sumTranslate_diagonalUnit (π : Representation ℂ (GeneralLinear n F) V)
    (d : Fin n → Fˣ) (v : V) :
    π (Whittaker.diagonalUnit d) (P.sumTranslate π v) =
      P.sumTranslate π (π (Whittaker.diagonalUnit d) v) := by
  let := Fintype.ofFinite (P.subgroup (F := F))
  exact sum_subgroup_normalizer π P.subgroup (Whittaker.diagonalUnit d)
    (P.diagonalConjugation d) (fun h => by
      change h.val * Whittaker.diagonalUnit d =
        Whittaker.diagonalUnit d *
          ((Whittaker.diagonalUnit d)⁻¹ * h.val * Whittaker.diagonalUnit d)
      group) v

theorem sumTranslate_smul (π : Representation ℂ (GeneralLinear n F) V) (a : ℂ) (v : V) :
    P.sumTranslate π (a • v) = a • P.sumTranslate π v := by
  simp only [sumTranslate, map_smul, Finset.smul_sum]

end FiniteGeneralLinear.RootPattern
