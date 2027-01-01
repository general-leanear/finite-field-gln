module

public import FiniteGeneralLinear.FiniteGroup.Constituents.Constituents
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Finite-dimensional constituents in arbitrary characteristic

A nonzero finite-dimensional representation has both an irreducible
subrepresentation and an irreducible quotient. These statements use the
finite-dimensional chain conditions and do not assume semisimplicity.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped MonoidAlgebra

variable {k G V : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- Every nonzero finite-dimensional representation has an irreducible
subrepresentation over any coefficient field. -/
theorem exists_irreducible_subrepresentation_modular [Nontrivial V]
    (ρ : Representation k G V) :
    ∃ S : Subrepresentation ρ, Representation.IsIrreducible S.toRepresentation := by
  let : Module.Finite k ρ.asModule := Module.Finite.equiv ρ.asModuleEquiv.symm
  let : Nontrivial ρ.asModule := ρ.asModuleEquiv.toEquiv.nontrivial
  let : IsArtinian k[G] ρ.asModule := isArtinian_of_tower k inferInstance
  have hex : ({p : Submodule k[G] ρ.asModule | p ≠ ⊥} : Set _).Nonempty :=
    ⟨⊤, top_ne_bot⟩
  obtain ⟨p, hp, hmin⟩ := IsArtinian.set_has_minimal _ hex
  have hatom : IsAtom p := by
    refine ⟨hp, ?_⟩
    intro q hq
    by_contra hq0
    exact hmin q hq0 hq
  let : IsSimpleModule k[G] p := isSimpleModule_iff_isAtom.mpr hatom
  exact ⟨Subrepresentation.ofSubmodule' p, irreducible_of_simple_submodule ρ p⟩

omit [Module.Finite k V] in
/-- A maximal invariant subspace gives an irreducible quotient representation. -/
theorem quotient_irreducible_of_coatom (ρ : Representation k G V)
    (p : Submodule k[G] ρ.asModule) (hp : IsCoatom p) :
    Representation.IsIrreducible (Subrepresentation.ofSubmodule' p).quotient := by
  let S := Subrepresentation.ofSubmodule' p
  let q : ρ.IntertwiningMap S.quotient := ⟨S.toSubmodule.mkQ, by intro g; ext v; rfl⟩
  let f := Representation.IntertwiningMap.equivLinearMapAsModule ρ S.quotient q
  have hk : f.ker = p := by
    ext x
    change (Submodule.Quotient.mk x : V ⧸ S.toSubmodule) = 0 ↔ x ∈ p
    exact Submodule.Quotient.mk_eq_zero S.toSubmodule
  have hf : Function.Surjective f := by
    intro z
    induction z using Submodule.Quotient.induction_on with
    | _ z => exact ⟨z, rfl⟩
  let e := (Submodule.quotEquivOfEq p f.ker hk.symm).trans (f.quotKerEquivOfSurjective hf)
  let : IsSimpleModule k[G] (ρ.asModule ⧸ p) := isSimpleModule_iff_isCoatom.mpr hp
  apply (Representation.irreducible_iff_isSimpleModule_asModule _).mpr
  exact IsSimpleModule.congr e.symm

/-- Every nonzero finite-dimensional representation has an irreducible
quotient over any coefficient field. -/
theorem exists_irreducible_quotient_modular [Nontrivial V]
    (ρ : Representation k G V) :
    ∃ S : Subrepresentation ρ, Representation.IsIrreducible S.quotient := by
  let : Module.Finite k ρ.asModule := Module.Finite.equiv ρ.asModuleEquiv.symm
  let : Nontrivial ρ.asModule := ρ.asModuleEquiv.toEquiv.nontrivial
  let : IsNoetherian k[G] ρ.asModule := isNoetherian_of_tower k inferInstance
  have hex : ({p : Submodule k[G] ρ.asModule | p ≠ ⊤} : Set _).Nonempty :=
    ⟨⊥, bot_ne_top⟩
  obtain ⟨p, hp, hmax⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian k[G] ρ.asModule) _ hex
  have hcoatom : IsCoatom p := by
    refine ⟨hp, ?_⟩
    intro q hpq
    by_contra hq
    exact hmax q hq hpq
  exact ⟨Subrepresentation.ofSubmodule' p, quotient_irreducible_of_coatom ρ p hcoatom⟩

end FiniteGeneralLinear
