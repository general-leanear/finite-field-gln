module

public import FiniteGeneralLinear.ParabolicInduction.Products.TwoFactorInduction
public import Mathlib.RepresentationTheory.Rep.Basic

/-! # Iterated induction by a fixed cuspidal factor

This is the actual left-associated induction `σ ◦ χ ◦ ⋯ ◦ χ`, with
one new positive block at each step. Bundling with mathlib's `Rep`
keeps track of the changing induced-function spaces.

## References

- Carmon2023, §5.1, branching tables (5.1)–(5.2), and Lemmas 5.2–5.4
(cuspidal Speh and Steinberg
  induction).
-/

@[expose] public section

noncomputable section

universe u v

namespace FiniteGeneralLinear

open scoped TensorProduct

/-- The degree after adjoining `r` blocks of size `k`. -/
def iteratedInductionDegree (a k : ℕ) : ℕ → ℕ
  | 0 => a
  | r + 1 => iteratedInductionDegree a k r + k

theorem iteratedInductionDegree_eq (a k r : ℕ) :
    iteratedInductionDegree a k r = a + r * k := by
  induction r with
  | zero => simp [iteratedInductionDegree]
  | succ r ih => rw [iteratedInductionDegree, ih]; ring

theorem iteratedInductionDegree_pos {a : ℕ} (ha : 0 < a) (k r : ℕ) :
    0 < iteratedInductionDegree a k r := by
  rw [iteratedInductionDegree_eq]
  exact lt_of_lt_of_le ha (Nat.le_add_right a (r * k))

variable {F : Type u} [Field F] {a k : ℕ}
  (χ : IrreducibleCharacter ℂ (GeneralLinear k F)) (hk : 0 < k) (ha : 0 < a)

/-- Add the actual fixed cuspidal block repeatedly, using the ordinary binary tensor. -/
def iteratedCuspidalInduction (σ : Rep.{max u v} ℂ (GeneralLinear a F)) :
    (r : ℕ) → Rep.{max u v} ℂ (GeneralLinear (iteratedInductionDegree a k r) F)
  | 0 => σ
  | r + 1 => Rep.of (twoFactorInduction (iteratedInductionDegree_pos ha k r) hk
      (iteratedCuspidalInduction σ r).ρ χ.representation)

instance iteratedCuspidalInduction_finite [Finite F]
    (σ : Rep.{max u v} ℂ (GeneralLinear a F)) [Module.Finite ℂ σ] (r : ℕ) :
    Module.Finite ℂ (iteratedCuspidalInduction χ hk ha σ r) := by
  induction r with
  | zero => exact inferInstanceAs (Module.Finite ℂ σ)
  | succ r ih =>
    let := ih
    let := Fintype.ofFinite (GeneralLinear (iteratedInductionDegree a k r + k) F)
    have hten : Module.Finite ℂ ((iteratedCuspidalInduction χ hk ha σ r) ⊗[ℂ]
        (Fin χ.dimension → ℂ)) := by infer_instance
    let := hten
    change Module.Finite ℂ (InducedSpace _ _)
    exact Module.Finite.of_injective (Submodule.subtype _) Subtype.val_injective

end FiniteGeneralLinear
