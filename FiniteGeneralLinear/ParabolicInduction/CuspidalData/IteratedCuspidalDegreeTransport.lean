module

public import FiniteGeneralLinear.ParabolicInduction.CuspidalData.IteratedCuspidalInduction
public import FiniteGeneralLinear.ParabolicInduction.Blocks.GeneralLinearRepDegreeTransport

/-! # Degree transport commutes with the actual iterated induction

## References

- Carmon2023, §5.1, branching tables (5.1)–(5.2), and Lemmas 5.2–5.4
(cuspidal Speh and Steinberg
  induction).
-/

@[expose] public section

noncomputable section

universe u v

namespace FiniteGeneralLinear

variable {F : Type u} [Field F] {k a b : ℕ}
  (χ : IrreducibleCharacter ℂ (GeneralLinear k F)) (hk : 0 < k)

/-- Transport across equal degrees commutes with iterated cuspidal induction. -/
theorem iteratedCuspidalInduction_degreeEquiv_heq (ha : 0 < a) (hb : 0 < b)
    (h : a = b) (σ : Rep.{max u v} ℂ (GeneralLinear a F)) (r : ℕ) :
    HEq (iteratedCuspidalInduction χ hk ha σ r)
      (iteratedCuspidalInduction χ hk hb (generalLinearRepDegreeEquiv h σ) r) := by
  subst b
  rfl

end FiniteGeneralLinear
