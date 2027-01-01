module

public import FiniteGeneralLinear.FiniteGroup.Representations.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi

/-! # Characters of a finite additive product are determined on its coordinates

## References

- Related character-extension construction: Related product-group character decomposition:
  Carmon2023, Theorem 3.15.
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {k I A : Type*} [CommRing k] [Fintype I] [DecidableEq I] [AddCommGroup A]

omit [Fintype I] in
/-- Characters of a finite product are determined by their restrictions to the individual
coordinates. -/
theorem character_additive_pi_ext [Finite I] (χ η : Character k (Multiplicative (I → A)))
    (h : ∀ i a, χ (Multiplicative.ofAdd (Pi.single i a)) =
      η (Multiplicative.ofAdd (Pi.single i a))) : χ = η := by
  classical
  let := Fintype.ofFinite (I)
  apply DFunLike.ext
  intro x
  have hs (s : Finset I) :
      χ (Multiplicative.ofAdd (∑ i ∈ s, Pi.single i (x.toAdd i))) =
        η (Multiplicative.ofAdd (∑ i ∈ s, Pi.single i (x.toAdd i))) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      change χ (Multiplicative.ofAdd (Pi.single i (x.toAdd i)) *
        Multiplicative.ofAdd (∑ j ∈ s, Pi.single j (x.toAdd j))) =
        η (Multiplicative.ofAdd (Pi.single i (x.toAdd i)) *
          Multiplicative.ofAdd (∑ j ∈ s, Pi.single j (x.toAdd j)))
      rw [map_mul, map_mul, h, ih]
  simpa only [Finset.univ_sum_single, ofAdd_toAdd] using hs Finset.univ

end FiniteGeneralLinear
