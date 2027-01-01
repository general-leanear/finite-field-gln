module

public import FiniteGeneralLinear.FiniteGroup.Constituents.SubquotientInduction
public import FiniteGeneralLinear.ParabolicInduction.Products.Basic

/-!
# Subquotients under parabolic induction

Inflation and subgroup induction both preserve subquotients. This gives the
refinement step needed when irreducible Levi data arise only as quotients of
tensor products in modular characteristic.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F k V W : Type*} [Field F] [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {n : ℕ}

/-- Parabolic induction carries Levi subquotients to subquotients. -/
theorem IsSubquotient.parabolicInduction (μ : Composition n)
    {ρ : Representation k (LeviGroup (F := F) μ) V}
    {σ : Representation k (LeviGroup (F := F) μ) W} (h : IsSubquotient ρ σ) :
    IsSubquotient (FiniteGeneralLinear.parabolicInduction μ ρ)
      (FiniteGeneralLinear.parabolicInduction μ σ) :=
  (h.comp (leviProjection μ)).induced (parabolic μ)

/-- An embedded representation remains a subquotient after refining the
Levi inducing representation by a larger representation. -/
theorem IsSubrepresentation.subquotient_of_parabolic_refinement {U : Type*}
    [AddCommGroup U] [Module k U] (μ : Composition n)
    {π : Representation k (GeneralLinear n F) U}
    {ρ : Representation k (LeviGroup (F := F) μ) V}
    {σ : Representation k (LeviGroup (F := F) μ) W}
    (hπ : IsSubrepresentation π (parabolicInduction μ ρ)) (h : IsSubquotient ρ σ) :
    IsSubquotient π (parabolicInduction μ σ) :=
  hπ.isSubquotient.trans (h.parabolicInduction μ)

end FiniteGeneralLinear
