module

public import FiniteGeneralLinear.Whittaker.Patterns.PatternScaling
public import FiniteGeneralLinear.Whittaker.Patterns.PatternCommutator

/-! # Characters of the general linear group

Diagonal matrices and elementary transvections generate the general
linear group over a field. A character trivial on the transvections is
therefore determined by its restriction to the diagonal torus. This is
the generation step in Carmon's Corollary 6.20.

## References

- Related determinant characters and Whittaker models: Carmon2023,
§4.2; Math738Lectures, Chapter
  6, §“Whittaker vectors and parabolic induction.”
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F A : Type*} [Field F] [Group A] {n : ℕ}

theorem generalLinearHom_ext_diagonal_roots (χ η : GeneralLinear n F →* A)
    (hd : ∀ d : Fin n → Fˣ, χ (diagonalUnit d) = η (diagonalUnit d))
    (hr : ∀ (i j : Fin n) (hij : i ≠ j) (t : F),
      χ (RootPattern.rootUnit i j hij t) = η (RootPattern.rootUnit i j hij t)) : χ = η := by
  apply DFunLike.ext
  intro g
  let P : Matrix (Fin n) (Fin n) F → Prop :=
    fun M => ∀ x : GeneralLinear n F, x.val = M → χ x = η x
  have hdet : g.val.det ≠ 0 := (Matrix.GeneralLinearGroup.det g).ne_zero
  have hP : P g.val := by
    apply Matrix.diagonal_transvection_induction_of_det_ne_zero P g.val hdet
    · intro D hD x hx
      have hp : ∏ i, D i ≠ 0 := by simpa only [Matrix.det_diagonal] using hD
      let d : Fin n → Fˣ := fun i => Units.mk0 (D i)
        ((Finset.prod_ne_zero_iff.mp hp) i (Finset.mem_univ i))
      have hx' : x = diagonalUnit d := Units.ext hx
      rw [hx']
      exact hd d
    · intro t x hx
      have hx' : x = RootPattern.rootUnit t.i t.j t.hij t.c := Units.ext hx
      rw [hx']
      exact hr t.i t.j t.hij t.c
    · intro M N hM hN hPM hPN x hx
      let a := Matrix.GeneralLinearGroup.mkOfDetNeZero M hM
      let b := Matrix.GeneralLinearGroup.mkOfDetNeZero N hN
      have hx' : x = a * b := Units.ext hx
      rw [hx', map_mul, map_mul, hPM a rfl, hPN b rfl]
  exact hP g rfl

theorem rootUnit_det (i j : Fin n) (hij : i ≠ j) (t : F) :
    Matrix.GeneralLinearGroup.det (RootPattern.rootUnit i j hij t) = 1 := by
  classical
  apply Units.ext
  exact Matrix.det_transvection_of_ne i j hij t

theorem diagonalUnit_rootUnit_conjugate (d : Fin n → Fˣ)
    (i j : Fin n) (hij : i ≠ j) (t : F) :
    (diagonalUnit d)⁻¹ * RootPattern.rootUnit i j hij t * diagonalUnit d =
      RootPattern.rootUnit i j hij ((d i : F)⁻¹ * t * (d j : F)) := by
  apply Units.ext
  ext a b
  rw [diagonalUnit_conjugate_entry, RootPattern.rootUnit_entry, RootPattern.rootUnit_entry]
  by_cases hab : a = b
  · subst b
    have hn : ¬ (i = a ∧ j = a) := by rintro ⟨rfl, rfl⟩; exact hij rfl
    simp [hn]
  · by_cases hr : i = a ∧ j = b
    · rcases hr with ⟨rfl, rfl⟩
      simp [hab]
    · simp [hab, hr]

variable {B : Type*} [CommGroup B]

theorem generalLinearCharacter_root_of_three_le (χ : GeneralLinear n F →* B)
    (hn : 3 ≤ n) (i j : Fin n) (hij : i ≠ j) (t : F) :
    χ (RootPattern.rootUnit i j hij t) = 1 := by
  obtain ⟨a, hai, haj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by omega)
  have he := congrArg χ (RootPattern.rootUnit_chain i a j hai.symm haj hij t 1)
  simp only [map_mul, mul_one] at he
  have hc : χ (RootPattern.rootUnit a j haj 1) * χ (RootPattern.rootUnit i a hai.symm t) *
      χ (RootPattern.rootUnit i j hij t) =
        χ (RootPattern.rootUnit a j haj 1) * χ (RootPattern.rootUnit i a hai.symm t) :=
    he.symm.trans (mul_comm _ _)
  exact mul_left_cancel (hc.trans (mul_one _).symm)

/-- A diagonal commutator kills each root character as soon as the
field has a unit different from one, as in the proof of Corollary 6.20.
-/
theorem generalLinearCharacter_root_of_unit (χ : GeneralLinear n F →* B)
    (a : Fˣ) (ha : a ≠ 1) (i j : Fin n) (hij : i ≠ j) (t : F) :
    χ (RootPattern.rootUnit i j hij t) = 1 := by
  classical
  let d : Fin n → Fˣ := fun r => if r = j then a else 1
  have hi : d i = 1 := ite_eq_right hij
  have hj : d j = a := ite_eq_left rfl
  have hc (s : F) : χ (RootPattern.rootUnit i j hij (s * (a : F))) =
      χ (RootPattern.rootUnit i j hij s) := by
    have he := congrArg χ (diagonalUnit_rootUnit_conjugate d i j hij s)
    simp only [hi, hj, Units.val_one, inv_one, one_mul] at he
    have hh : χ ((diagonalUnit d)⁻¹ * RootPattern.rootUnit i j hij s * diagonalUnit d) =
        χ (RootPattern.rootUnit i j hij s) := by
      simp [map_mul, mul_comm, mul_left_comm]
    exact he.symm.trans hh
  have ha' : (a : F) - 1 ≠ 0 := sub_ne_zero.mpr (fun he => ha (Units.ext he))
  let s := t / ((a : F) - 1)
  have hs : s * (a : F) = s + t := by
    dsimp [s]
    field_simp
    ring
  have he := hc s
  rw [hs, RootPattern.rootUnit_add, map_mul] at he
  exact mul_left_cancel (he.trans (mul_one _).symm)

theorem generalLinearCharacter_eq_det (χ : GeneralLinear n F →* B) (ω : Fˣ →* B)
    (hd : ∀ d : Fin n → Fˣ, χ (diagonalUnit d) =
      ω (Matrix.GeneralLinearGroup.det (diagonalUnit d)))
    (h : n ≠ 2 ∨ ∃ a : Fˣ, a ≠ 1) : χ = ω.comp Matrix.GeneralLinearGroup.det := by
  apply generalLinearHom_ext_diagonal_roots χ (ω.comp Matrix.GeneralLinearGroup.det) hd
  intro i j hij t
  have hr : χ (RootPattern.rootUnit i j hij t) = 1 := by
    rcases h with hn | ⟨a, ha⟩
    · by_cases hn' : 3 ≤ n
      · exact generalLinearCharacter_root_of_three_le χ hn' i j hij t
      · have hi := i.isLt
        have hj := j.isLt
        exact (hij (Fin.ext (by omega))).elim
    · exact generalLinearCharacter_root_of_unit χ a ha i j hij t
  rw [hr, MonoidHom.comp_apply, rootUnit_det, map_one]

end FiniteGeneralLinear.Whittaker
