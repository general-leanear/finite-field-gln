module

public import FiniteGeneralLinear.FiniteGroup.Mackey.MackeyRepresentatives
public import FiniteGeneralLinear.ParabolicInduction.Bruhat.BruhatUniqueness
public import FiniteGeneralLinear.ParabolicInduction.Products.Basic

/-!
# Mackey decomposition for parabolic induction

The first step of Theorem 3.15, with the summands indexed by parameter matrices
and attached to the concrete matrices `w_A`. The source corresponds to the
column composition and the target to the row composition, as in our `K\G/H`
convention for Mackey kernels.
-/

@[expose] public section

namespace FiniteGeneralLinear

open scoped BigOperators

variable {F k V W : Type*} [Field F] [Finite F] [Field k] [CharZero k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {n : ℕ} (μ ν : Composition n)
  (ρ : Representation k (LeviGroup (F := F) ν) V)
  (τ : Representation k (LeviGroup (F := F) μ) W)

/-- Mackey's theorem with the Bruhat representatives `w_A`. -/
noncomputable def parabolicMackey :
    (parabolicInduction ν ρ).IntertwiningMap (parabolicInduction μ τ) ≃ₗ[k]
      (∀ A : ParameterMatrix μ ν, MackeyFiber (inflate ν ρ) (inflate μ τ) A.representative) := by
  letI : Fintype (GeneralLinear n F) := Fintype.ofFinite _
  letI : Fintype (parabolic (F := F) ν) := Fintype.ofFinite _
  exact mackeyAtRepresentatives (k := k)
    (H := parabolic (F := F) ν) (K := parabolic (F := F) μ)
    (fun A : ParameterMatrix μ ν => A.representative (F := F)) (bruhatEquiv (F := F) μ ν)
    (fun A => (bruhatEquiv_apply (F := F) μ ν A).symm) (inflate ν ρ) (inflate μ τ)

/-- The sum of the dimensions of the intersection intertwining spaces.

Reference: Carmon2023, Theorems 3.15 and 3.18 (tabular multiplicity
and cuspidal intertwiners);
Math738Lectures, Chapter 4, sections on parabolic induction and cuspidal representations.
-/
theorem finrank_parabolic_intertwining [Module.Finite k V] [Module.Finite k W] :
    Module.finrank k ((parabolicInduction ν ρ).IntertwiningMap (parabolicInduction μ τ)) =
      ∑ A : ParameterMatrix μ ν,
        Module.finrank k (MackeyFiber (inflate ν ρ) (inflate μ τ) A.representative) := by
  rw [(parabolicMackey μ ν ρ τ).finrank_eq, Module.finrank_pi_fintype]

end FiniteGeneralLinear
