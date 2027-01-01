module

public import FiniteGeneralLinear.ParabolicInduction.CuspidalData.IteratedCuspidalInduction
public import FiniteGeneralLinear.ParabolicInduction.InducingData.IrreducibleDegreeTransport

/-! # Starting an iterated cuspidal induction after its first step

The changing degrees and function spaces are transported only along
equalities. This is the bookkeeping for the one-copy endpoint of
Carmon's
Lemma 5.3.

## References

- Carmon2023, §5.1, branching tables (5.1)–(5.2), and Lemmas 5.2–5.4
(cuspidal Speh and Steinberg
  induction).
-/

@[expose] public section

noncomputable section

universe u v

namespace FiniteGeneralLinear

theorem iteratedInductionDegree_shift (a k r : ℕ) :
    iteratedInductionDegree (a + k) k r = iteratedInductionDegree a k (r + 1) := by
  induction r with
  | zero => rfl
  | succ r ih => exact congrArg (· + k) ih

variable {F : Type u} [Field F] {k : ℕ}
  (χ : IrreducibleCharacter ℂ (GeneralLinear k F)) (hk : 0 < k)

theorem twoFactorRep_heq {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (σ : Rep.{max u v} ℂ (GeneralLinear a F))
    (τ : Rep.{max u v} ℂ (GeneralLinear b F)) (hab : a = b) (hστ : HEq σ τ) :
    HEq (Rep.of (twoFactorInduction ha hk σ.ρ χ.representation))
      (Rep.of (twoFactorInduction hb hk τ.ρ χ.representation)) := by
  subst b
  have h : σ = τ := eq_of_heq hστ
  subst τ
  rfl

theorem iteratedCuspidalInduction_shift_heq {a : ℕ} (ha : 0 < a)
    (σ : Rep.{max u v} ℂ (GeneralLinear a F)) (r : ℕ) :
    HEq (iteratedCuspidalInduction χ hk ha σ (r + 1))
      (iteratedCuspidalInduction χ hk (by omega : 0 < a + k)
        (Rep.of (twoFactorInduction ha hk σ.ρ χ.representation)) r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    exact twoFactorRep_heq χ hk _ _ _ _ (iteratedInductionDegree_shift a k r).symm ih

/-- Equality transport of both the degree and a bundled induced representation. -/
theorem multiplicity_rep_heq {a b : ℕ} (hab : a = b)
    (η : IrreducibleCharacter ℂ (GeneralLinear a F))
    (σ : Rep.{max u v} ℂ (GeneralLinear a F))
    (τ : Rep.{max u v} ℂ (GeneralLinear b F)) (hστ : HEq σ τ) :
    multiplicity (irreducibleDegreeEquiv hab η) τ.ρ = multiplicity η σ.ρ := by
  subst b
  have h : σ = τ := eq_of_heq hστ
  subst τ
  rfl

end FiniteGeneralLinear
