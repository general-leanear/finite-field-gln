module

public import FiniteGeneralLinear.FiniteGroup.Representations.SchurCriterion

/-!
# Irreducible constituents and splitting

Maschke's theorem supplies irreducible subrepresentations and equivariant
retractions. These are the existence and separation tools used in the
cuspidal-support arguments.

## References

- Related irreducible constituents and multiplicity: Carmon2023,
§2.1, Theorem 2.5; Theorem 3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped MonoidAlgebra

variable {k G U V W : Type*} [Field k] [Group G]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- Containment as a subrepresentation, expressed by an injective intertwiner. -/
def IsSubrepresentation (ρ : Representation k G V) (σ : Representation k G W) : Prop :=
  ∃ A : ρ.IntertwiningMap σ, Function.Injective A

theorem IsSubrepresentation.refl (ρ : Representation k G V) : IsSubrepresentation ρ ρ :=
  ⟨Representation.IntertwiningMap.id ρ, Function.injective_id⟩

theorem IsSubrepresentation.trans {ρ : Representation k G U} {σ : Representation k G V}
    {τ : Representation k G W} (hρ : IsSubrepresentation ρ σ)
    (hσ : IsSubrepresentation σ τ) : IsSubrepresentation ρ τ := by
  obtain ⟨A, hA⟩ := hρ
  obtain ⟨B, hB⟩ := hσ
  exact ⟨B.comp A, hB.comp hA⟩

/-- The canonical inclusion of a subrepresentation. -/
def subrepresentationInclusion {ρ : Representation k G V} (S : Subrepresentation ρ) :
    S.toRepresentation.IntertwiningMap ρ :=
  ⟨S.toSubmodule.subtype, fun _ => rfl⟩

/-- An injective intertwiner identifies its source with its invariant range. -/
def intertwinerRangeEquiv {ρ : Representation k G V} {σ : Representation k G W}
    (A : ρ.IntertwiningMap σ) (hA : Function.Injective A) : ρ.Equiv A.range.toRepresentation :=
  Representation.Equiv.mk (LinearEquiv.ofInjective A.toLinearMap hA) (by
    intro g
    ext v
    exact congrArg (fun f : V →ₗ[k] W => f v) (A.isIntertwining' g))

/-- An irreducible representation has a nonzero underlying vector space. -/
theorem irreducible_nontrivial (σ : Representation k G U) [Representation.IsIrreducible σ] :
    Nontrivial U := by
  let : Nontrivial σ.asModule := IsSimpleModule.nontrivial k[G] σ.asModule
  exact σ.asModuleEquiv.symm.toEquiv.nontrivial

/-- The inclusion of an irreducible subrepresentation is nonzero. -/
theorem subrepresentationInclusion_ne_zero (ρ : Representation k G V)
    (S : Subrepresentation ρ) [Representation.IsIrreducible S.toRepresentation] :
    subrepresentationInclusion S ≠ 0 := by
  let := irreducible_nontrivial S.toRepresentation
  obtain ⟨v, hv⟩ := exists_ne (0 : S.toSubmodule)
  intro hz
  apply hv
  apply Subtype.ext
  exact congrArg (fun A : S.toRepresentation.IntertwiningMap ρ => A v) hz

/-- Complementary subrepresentations are complementary as vector subspaces. -/
theorem subrepresentation_isCompl {ρ : Representation k G V}
    {S T : Subrepresentation ρ} (h : IsCompl S T) : IsCompl S.toSubmodule T.toSubmodule :=
  ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule h.inf_eq_bot),
    codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule h.sup_eq_top)⟩

/-- Addition identifies the direct sum of complementary subrepresentations with the ambient one. -/
def subrepresentationComplementEquiv {ρ : Representation k G V}
    (S T : Subrepresentation ρ) (h : IsCompl S T) :
    (S.toRepresentation.prod T.toRepresentation).Equiv ρ :=
  Representation.Equiv.mk (S.toSubmodule.prodEquivOfIsCompl T.toSubmodule
    (subrepresentation_isCompl h)) (by
      intro g
      apply LinearMap.ext
      intro v
      change ρ g v.1.val + ρ g v.2.val = ρ g (v.1.val + v.2.val)
      exact (map_add (ρ g) _ _).symm)

/-- A simple group-algebra submodule gives an irreducible subrepresentation. -/
theorem irreducible_of_simple_submodule (ρ : Representation k G V)
    (p : Submodule k[G] ρ.asModule) [IsSimpleModule k[G] p] :
    Representation.IsIrreducible (Subrepresentation.ofSubmodule' p).toRepresentation := by
  let S := Subrepresentation.ofSubmodule' p
  let f := Representation.IntertwiningMap.equivLinearMapAsModule S.toRepresentation ρ
    (subrepresentationInclusion S)
  let f' : S.toRepresentation.asModule →ₗ[k[G]] p :=
    f.codRestrict p (fun v => v.property)
  have hf : Function.Bijective f' := by
    constructor
    · intro v w h
      exact Subtype.ext (congrArg Subtype.val h)
    · intro v
      exact ⟨⟨v.val, v.property⟩, rfl⟩
  apply (Representation.irreducible_iff_isSimpleModule_asModule _).mpr
  exact IsSimpleModule.congr (LinearEquiv.ofBijective f' hf)

variable [Finite G] [CharZero k]

/-- Every nonzero finite-group representation contains an irreducible subrepresentation. -/
theorem exists_irreducible_subrepresentation [Nontrivial V] (ρ : Representation k G V) :
    ∃ S : Subrepresentation ρ, Representation.IsIrreducible S.toRepresentation := by
  let : Nontrivial ρ.asModule := ρ.asModuleEquiv.toEquiv.nontrivial
  let : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨p, hp⟩ := IsSemisimpleModule.exists_simple_submodule k[G] ρ.asModule
  let := hp
  exact ⟨Subrepresentation.ofSubmodule' p, irreducible_of_simple_submodule ρ p⟩

/-- Every injective intertwiner has an equivariant retraction in characteristic zero. -/
theorem exists_intertwining_retraction (ρ : Representation k G V) (σ : Representation k G W)
    (A : ρ.IntertwiningMap σ) (hA : Function.Injective A) :
    ∃ B : σ.IntertwiningMap ρ, B.comp A = Representation.IntertwiningMap.id ρ := by
  let : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let f := Representation.IntertwiningMap.equivLinearMapAsModule ρ σ A
  have hf : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr hA
  obtain ⟨b, hb⟩ := MonoidAlgebra.exists_leftInverse_of_injective f hf
  refine ⟨(Representation.IntertwiningMap.equivLinearMapAsModule σ ρ).symm b, ?_⟩
  apply Representation.IntertwiningMap.ext
  ext v
  exact congrArg (fun t : Module.End k[G] ρ.asModule => t v) hb

/-- A common nonzero subrepresentation produces a nonzero intertwiner between the ambient spaces. -/
theorem exists_nonzero_intertwiner_of_common_subrepresentation [Nontrivial U]
    (τ : Representation k G U) (ρ : Representation k G V) (σ : Representation k G W)
    (hρ : IsSubrepresentation τ ρ) (hσ : IsSubrepresentation τ σ) :
    ∃ A : ρ.IntertwiningMap σ, A ≠ 0 := by
  obtain ⟨i, hi⟩ := hρ
  obtain ⟨j, hj⟩ := hσ
  obtain ⟨r, hr⟩ := exists_intertwining_retraction τ ρ i hi
  refine ⟨j.comp r, ?_⟩
  intro hz
  obtain ⟨v, hv⟩ := exists_ne (0 : U)
  have he := congrArg (fun A : ρ.IntertwiningMap σ => A (i v)) hz
  have hv' := congrArg (fun A : τ.IntertwiningMap τ => A v) hr
  change r (i v) = v at hv'
  change j (r (i v)) = 0 at he
  rw [hv'] at he
  exact hv (hj (he.trans (map_zero j).symm))

end FiniteGeneralLinear
