module

public import FiniteGeneralLinear.Whittaker.Models.Basic
public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterConjugation

/-! # Independence of the scale of the additive character

## References

- Math738Lectures, Exercise 7.2; Roditty2010, §2.4, pp. 9–12.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F V : Type*} [Field F] {n : ℕ} [AddCommGroup V] [Module ℂ V]

/-- A diagonal matrix with prescribed nonzero entries. -/
def diagonalUnit (d : Fin n → Fˣ) : GeneralLinear n F where
  val := Matrix.diagonal (fun i => (d i : F))
  inv := Matrix.diagonal (fun i => ((d i)⁻¹ : Fˣ))
  val_inv := by simp [Matrix.diagonal_mul_diagonal]
  inv_val := by simp [Matrix.diagonal_mul_diagonal]

theorem diagonalUnit_conjugate_entry (d : Fin n → Fˣ) (g : GeneralLinear n F) (i j : Fin n) :
    ((diagonalUnit d)⁻¹ * g * diagonalUnit d).val i j =
      (d i : F)⁻¹ * g.val i j * (d j : F) := by
  simp [diagonalUnit, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- Conjugation by a diagonal unit preserves the upper unipotent group. -/
def diagonalConjugation (d : Fin n → Fˣ) :
    upperUnipotent (F := F) n ≃* upperUnipotent (F := F) n where
  toFun u := ⟨(diagonalUnit d)⁻¹ * u.val * diagonalUnit d, (mem_upperUnipotent_iff _).mpr ⟨
    fun i j h => by rw [diagonalUnit_conjugate_entry, upperUnipotent_below u i j h]; simp,
    fun i => by rw [diagonalUnit_conjugate_entry, upperUnipotent_diag]; simp⟩⟩
  invFun u := ⟨diagonalUnit d * u.val * (diagonalUnit d)⁻¹, by
    have hd : diagonalUnit (fun i => (d i)⁻¹) = (diagonalUnit d)⁻¹ := by
      apply Units.ext
      rfl
    rw [← hd]
    have hd' : diagonalUnit d = (diagonalUnit (fun i => (d i)⁻¹))⁻¹ := by rw [hd, inv_inv]
    nth_rw 1 [hd']
    apply (mem_upperUnipotent_iff _).mpr
    constructor
    · intro i j h
      rw [diagonalUnit_conjugate_entry, upperUnipotent_below u i j h]
      simp
    · intro i
      rw [diagonalUnit_conjugate_entry, upperUnipotent_diag]
      simp⟩
  left_inv u := by apply Subtype.ext; simp [mul_assoc]
  right_inv u := by apply Subtype.ext; simp [mul_assoc]
  map_mul' u v := by apply Subtype.ext; simp [mul_assoc]

/-- The diagonal matrix `diag(1,a,…,a^(n−1))`. -/
def scalingDiagonal (a : Fˣ) : GeneralLinear n F := diagonalUnit (fun i => a ^ i.val)

theorem simpleRootSum_diagonalConjugation (a : Fˣ) (u : upperUnipotent (F := F) n) :
    simpleRootSum (diagonalConjugation (fun i => a ^ i.val) u).val.val =
      (a : F) * simpleRootSum u.val.val := by
  unfold simpleRootSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  change ((diagonalUnit (fun i => a ^ i.val))⁻¹ * u.val * diagonalUnit (fun i => a ^ i.val)).val
    p.val.1 p.val.2 = _
  rw [diagonalUnit_conjugate_entry]
  simp only [Units.val_pow_eq_pow_val]
  rw [← p.property, pow_succ]
  have hn : (a : F) ^ p.val.1.val ≠ 0 := pow_ne_zero _ a.ne_zero
  field_simp

theorem character_scale (ψ : AddChar F ℂ) (a : Fˣ) :
    (character (n := n) ψ).comp (diagonalConjugation (fun i => a ^ i.val)).toMonoidHom =
      character (ψ.mulShift (a : F)) := by
  apply MonoidHom.ext
  intro u
  apply Units.ext
  change ψ (simpleRootSum (diagonalConjugation (fun i => a ^ i.val) u).val.val) =
    ψ ((a : F) * simpleRootSum u.val.val)
  rw [simpleRootSum_diagonalConjugation]

/-- Scaling the additive character transports Whittaker vectors by `π(diag(1,a,…))`. -/
def scalingEquiv (π : Representation ℂ (GeneralLinear n F) V) (ψ : AddChar F ℂ) (a : Fˣ) :
    vectors π ψ ≃ₗ[ℂ] vectors π (ψ.mulShift (a : F)) :=
  (characterSpaceConjugation π (upperUnipotent n) (character ψ) (scalingDiagonal a)
    (diagonalConjugation (fun i => a ^ i.val)) (fun u => by
      change u.val * scalingDiagonal a =
        scalingDiagonal a * ((scalingDiagonal a)⁻¹ * u.val * scalingDiagonal a)
      group)).trans (LinearEquiv.ofEq _ _ (congrArg
        (characterSpace (π.comp (upperUnipotent n).subtype)) (character_scale ψ a)))

@[simp]
theorem scalingEquiv_apply (π : Representation ℂ (GeneralLinear n F) V)
    (ψ : AddChar F ℂ) (a : Fˣ) (v : vectors π ψ) :
    (scalingEquiv π ψ a v).val = π (scalingDiagonal a) v.val := rfl

theorem isGeneric_scale_iff (π : Representation ℂ (GeneralLinear n F) V)
    (ψ : AddChar F ℂ) (a : Fˣ) : IsGeneric π ψ ↔ IsGeneric π (ψ.mulShift (a : F)) := by
  change vectors π ψ ≠ ⊥ ↔ vectors π (ψ.mulShift (a : F)) ≠ ⊥
  rw [← Submodule.nontrivial_iff_ne_bot, ← Submodule.nontrivial_iff_ne_bot]
  exact (scalingEquiv π ψ a).toEquiv.nontrivial_congr

theorem isWhittakerType_scale_iff (π : Representation ℂ (GeneralLinear n F) V)
    (ψ : AddChar F ℂ) (a : Fˣ) :
    IsWhittakerType π ψ ↔ IsWhittakerType π (ψ.mulShift (a : F)) := by
  unfold IsWhittakerType
  rw [(scalingEquiv π ψ a).finrank_eq]

end FiniteGeneralLinear.Whittaker
