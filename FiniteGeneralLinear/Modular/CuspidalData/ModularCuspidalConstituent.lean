module

public import FiniteGeneralLinear.Modular.Jacquet.ModularCuspidalUnit
public import FiniteGeneralLinear.Modular.Constituents.ModularConstituents

/-!
# Irreducible inducing data in nondefining characteristic

A noncuspidal irreducible representation embeds into a proper parabolic
induction of an irreducible quotient of its Jacquet module. The quotient is
constructed using finite-dimensionality, without assuming that the Jacquet
module or the Levi representation is semisimple.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F k V : Type*} [Field F] [Finite F] [Field k]
  [AddCommGroup V] [Module k V] [Module.Finite k V] {n : ℕ}

/-- A noncuspidal irreducible embeds in a proper parabolic induction with
irreducible Levi data, in nondefining characteristic. -/
theorem exists_proper_modular_irreducible_levi_inducing_data
    (hq : (Nat.card F : k) ≠ 0) (ρ : Representation k (GeneralLinear n F) V)
    [Representation.IsIrreducible ρ] (hρ : ¬ IsCuspidal ρ) :
    ∃ μ : Composition n, 1 < μ.length ∧
      ∃ S : Subrepresentation (parabolicJacquet μ ρ),
        Representation.IsIrreducible S.quotient ∧
          IsSubrepresentation ρ (parabolicInduction μ S.quotient) := by
  obtain ⟨μ, hμ, hu⟩ := exists_injective_modularParabolicJacquetUnit_of_not_cuspidal hq ρ hρ
  have hunit : modularParabolicJacquetUnit μ hq ρ ≠ 0 := by
    intro hz
    let : Nontrivial V := irreducible_nontrivial ρ
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    apply hv
    apply hu
    rw [hz]
    simp
  have hJ : ParabolicJacquetSpace μ ρ ≠ ⊥ := by
    intro h
    apply hunit
    apply (modularParabolicJacquetUnit_eq_zero_iff μ hq ρ).mpr
    rwa [← parabolicJacquetSpace_eq]
  let : Nontrivial (ParabolicJacquetSpace μ ρ) := Submodule.nontrivial_iff_ne_bot.mpr hJ
  obtain ⟨S, hS⟩ := exists_irreducible_quotient_modular (parabolicJacquet μ ρ)
  let : Representation.IsIrreducible S.quotient := hS
  let q : (parabolicJacquet μ ρ).IntertwiningMap S.quotient :=
    ⟨S.toSubmodule.mkQ, by intro g; ext v; rfl⟩
  have hq' : q ≠ 0 := by
    let : Nontrivial (ParabolicJacquetSpace μ ρ ⧸ S.toSubmodule) :=
      irreducible_nontrivial S.quotient
    obtain ⟨z, hz⟩ := exists_ne (0 : ParabolicJacquetSpace μ ρ ⧸ S.toSubmodule)
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective S.toSubmodule z
    intro h
    apply hz
    exact congrArg (fun A : (parabolicJacquet μ ρ).IntertwiningMap S.quotient => A v) h
  let A := (modularParabolicAdjunction μ hq ρ S.quotient).symm q
  have hA : A ≠ 0 := by
    intro h
    exact hq' ((LinearEquiv.map_eq_zero_iff
      (modularParabolicAdjunction μ hq ρ S.quotient).symm).mp h)
  exact ⟨μ, hμ, S, hS, A, (Representation.IsIrreducible.injective_or_eq_zero A).resolve_right hA⟩

end FiniteGeneralLinear
