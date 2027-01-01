module

public import FiniteGeneralLinear.FiniteGroup.Jacquet.JacquetVanishing
public import FiniteGeneralLinear.ParabolicInduction.Products.Basic

/-!
# Cuspidality and proper parabolic induction

A cuspidal representation has no nonzero map into an induction from a proper
standard Levi. This proves the vanishing direction of the characterization
following Definition 3.17, without any irreducibility assumption.

## References

- Carmon2023, Definition 3.17 (cuspidality as vanishing of proper
Jacquet modules);
  Math738Lectures, Chapter 4, section on cuspidal representations.
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {F k V W : Type*} [Field F] [Finite F] [Field k] [CharZero k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {n : ℕ}
  (ρ : Representation k (GeneralLinear n F) V)

omit [Finite F] [CharZero k] in
/-- A proper parabolic kernel has no fixed vectors in a cuspidal representation. -/
theorem IsCuspidal.jacquet_kernel_eq_bot (hc : IsCuspidal ρ)
    (μ : Composition n) (hμ : 1 < μ.length) :
    jacquet (ρ.comp (parabolic μ).subtype) (leviProjection (F := F) μ).ker 1 = ⊥ := by
  rw [jacquet_trivial_map]
  exact hc μ hμ

/-- Cuspidal representations do not occur inside proper parabolic inductions. -/
theorem IsCuspidal.intertwiner_to_parabolicInduction_eq_zero (hc : IsCuspidal ρ)
    (μ : Composition n) (hμ : 1 < μ.length)
    (σ : Representation k (LeviGroup (F := F) μ) W)
    (A : ρ.IntertwiningMap (parabolicInduction μ σ)) : A = 0 := by
  apply inductionEvaluation_injective ρ (inflate μ σ)
  change inductionEvaluation ρ (inflate μ σ) A = 0
  exact intertwiner_eq_zero_of_trivial_target (ρ.comp (parabolic μ).subtype) (inflate μ σ)
    (leviProjection μ).ker (hc.jacquet_kernel_eq_bot ρ μ hμ)
    (inflate_trivial_on_kernel μ σ) _

end FiniteGeneralLinear
