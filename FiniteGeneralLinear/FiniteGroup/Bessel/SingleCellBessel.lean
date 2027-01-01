module

public import FiniteGeneralLinear.FiniteGroup.Induction.SingleCellEvaluation
public import FiniteGeneralLinear.FiniteGroup.Bessel.CharacterBessel

/-! # Bessel coefficients of an induced vector supported on one cell

Extend the compatible value at `w` by covariance on `H w K` and by zero
elsewhere. Project evaluation at `w` onto the character line to compute
its normalized matrix coefficient. This is the finite sum used in the
open-cell calculation of Carmon--Zelingher, §3.2.3.

## References

- Related open-cell Bessel support: Math738Lectures, Chapter 6, Lemma 6.3; Chapter 7, Proposition
  7.21.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V : Type*} [Field k] [CharZero k] [Group G]
  [AddCommGroup V] [Module k V]
  {H K : Subgroup G} (τ : Representation k H V) (χ : Character k K)

omit [CharZero k] in
theorem characterCellExtend_value (w : G) (v : characterCell τ χ w) :
    (characterCellExtend τ χ w v).val.val w = v.val := by
  change characterCellExtendFunction τ χ w v w = v.val
  simpa using characterCellExtend_at τ χ w v 1 1

omit [CharZero k] in
theorem characterCellExtend_zero (w : G) (v : characterCell τ χ w) (g : G)
    (hg : g ∉ DoubleCoset.doubleCoset w H K) :
    (characterCellExtend τ χ w v).val.val g = 0 := by
  classical
  exact dite_eq_right hg

omit [CharZero k] in
theorem characterCellExtend_ne_zero (w : G) (v : characterCell τ χ w)
    (hv : v ≠ 0) : characterCellExtend τ χ w v ≠ 0 := by
  intro he
  apply hv
  apply Subtype.ext
  have h := congrArg (fun f : jacquet (induced H τ) K χ => f.val.val w) he
  rw [characterCellExtend_value] at h
  exact h

variable [Fintype K]

/-- Evaluation after character projection is a character functional. -/
def inducedCellFunctional (w : G) (φ : Module.Dual k V) :
    Representation.IntertwiningMap ((induced H τ).comp K.subtype)
      (characterRepresentation χ) where
  toLinearMap :=
    (φ.comp ((LinearMap.proj w).comp (InducedSpace H τ).subtype)).comp
      (characterProjection ((induced H τ).comp K.subtype) χ)
  isIntertwining' u := by
    ext f
    change φ ((characterProjection ((induced H τ).comp K.subtype) χ
      (((induced H τ).comp K.subtype) u f)).val w) =
        (χ u : k) * φ ((characterProjection ((induced H τ).comp K.subtype) χ f).val w)
    rw [characterProjection_action]
    exact φ.map_smul (χ u : k) _

omit [CharZero k] in
theorem inducedCellFunctional_apply (w : G) (φ : Module.Dual k V)
    (f : InducedSpace H τ) :
    inducedCellFunctional τ χ w φ f =
      (Fintype.card K : k)⁻¹ * ∑ u : K, (χ u : k)⁻¹ * φ (f.val (w * u.val)) := by
  change φ ((characterProjection ((induced H τ).comp K.subtype) χ f).val w) = _
  rw [characterProjection_apply]
  simp only [Submodule.coe_smul, Submodule.coe_sum, Pi.smul_apply, Finset.sum_apply,
    map_smul, map_sum, smul_eq_mul]
  rfl

theorem inducedCellFunctional_extend (w : G) (φ : Module.Dual k V)
    (v : characterCell τ χ w) :
    inducedCellFunctional τ χ w φ (characterCellExtend τ χ w v).val = φ v.val := by
  change φ ((characterProjection ((induced H τ).comp K.subtype) χ
    (characterCellExtend τ χ w v).val).val w) = _
  rw [characterProjection_of_mem]
  · rw [characterCellExtend_value]
  · rw [← jacquet_eq_characterSpace]
    exact (characterCellExtend τ χ w v).property

variable [Module.Finite k (InducedSpace H τ)]

/-- The normalized matrix coefficient as the character-weighted cell sum. -/
theorem besselCoefficient_singleCell (w : G) (φ : Module.Dual k V)
    (v : characterCell τ χ w) (hv : φ v.val = 1)
    (hd : Module.finrank k (jacquet (induced H τ) K χ) = 1) (g : G) :
    besselCoefficient (induced H τ) K χ g =
      (Fintype.card K : k)⁻¹ * ∑ u : K, (χ u : k)⁻¹ *
        φ ((characterCellExtend τ χ w v).val.val (w * u.val * g)) := by
  let f := characterCellExtend τ χ w v
  have hf : f.val ∈ characterSpace ((induced H τ).comp K.subtype) χ := by
    rw [← jacquet_eq_characterSpace]
    exact f.property
  have hnorm : inducedCellFunctional τ χ w φ f.val = 1 :=
    (inducedCellFunctional_extend τ χ w φ v).trans hv
  have hdim : Module.finrank k (characterSpace ((induced H τ).comp K.subtype) χ) = 1 := by
    rwa [← jacquet_eq_characterSpace]
  rw [besselCoefficient_eq_functional (induced H τ) K χ
    (inducedCellFunctional τ χ w φ) ⟨f.val, hf⟩ hnorm hdim,
    inducedCellFunctional_apply]
  rfl

end FiniteGeneralLinear
