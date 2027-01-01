module

public import FiniteGeneralLinear.ParabolicInduction.CuspidalData.CuspidalData

/-! # Equality transport for cuspidal inducing data

## References

- Carmon2023, §5.1, branching tables (5.1)–(5.2), and Lemmas 5.2–5.4
(cuspidal Speh and Steinberg
  induction).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.CuspidalData

variable {F K : Type*} [Field F] [Field K] {m n : ℕ}

/-- Transport cuspidal inducing data across an equality of total degrees. -/
def degreeEquiv (h : m = n) : CuspidalData F K m ≃ CuspidalData F K n := by
  subst n
  exact Equiv.refl _

theorem degreeEquiv_induced_character (h : m = n) (D : CuspidalData F K m) :
    Representation.character (V := (degreeEquiv h D).Space) (degreeEquiv h D).induced =
      Representation.character (V := D.Space)
        (D.induced.comp (generalLinearCongr h.symm).toMonoidHom) := by
  subst n
  rfl

theorem degreeEquiv_classes
    (h : m = n) (D : CuspidalData F K m) : (degreeEquiv h D).classes = D.classes := by
  subst n
  rfl

end FiniteGeneralLinear.CuspidalData
