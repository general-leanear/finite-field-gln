module

public import FiniteGeneralLinear.FiniteGroup.Constituents.Constituents

/-!
# Subquotients of representations

In modular characteristic an irreducible constituent need not be a direct
summand. We express occurrence as a quotient of an invariant subspace and
prove its basic functorial properties without a semisimplicity assumption.
The preimage construction is the one used to compose subquotients.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G U V W : Type*} [Field k] [Group G]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- A representation occurs as a subquotient if it is a quotient of some
subrepresentation. -/
def IsSubquotient (ρ : Representation k G U) (σ : Representation k G V) : Prop :=
  ∃ S : Subrepresentation σ, ∃ A : S.toRepresentation.IntertwiningMap ρ,
    Function.Surjective A

/-- Every equivariant embedding exhibits its source as a subquotient. -/
theorem IsSubrepresentation.isSubquotient {ρ : Representation k G U}
    {σ : Representation k G V} (h : IsSubrepresentation ρ σ) : IsSubquotient ρ σ := by
  obtain ⟨A, hA⟩ := h
  let e := intertwinerRangeEquiv A hA
  exact ⟨A.range, e.symm.toIntertwiningMap, e.symm.surjective⟩

/-- A surjective intertwiner exhibits its target as a subquotient. -/
theorem IsSubquotient.of_surjective {ρ : Representation k G U} {σ : Representation k G V}
    (A : σ.IntertwiningMap ρ) (hA : Function.Surjective A) : IsSubquotient ρ σ := by
  refine ⟨⊤, A.comp (subrepresentationInclusion ⊤), ?_⟩
  intro u
  obtain ⟨v, rfl⟩ := hA u
  exact ⟨⟨v, by trivial⟩, rfl⟩

/-- Restriction along a group homomorphism preserves subquotients. -/
theorem IsSubquotient.comp {H : Type*} [Group H] {ρ : Representation k G U}
    {σ : Representation k G V} (h : IsSubquotient ρ σ) (φ : H →* G) :
    IsSubquotient (ρ.comp φ) (σ.comp φ) := by
  obtain ⟨S, A, hA⟩ := h
  let T : Subrepresentation (σ.comp φ) :=
    ⟨S.toSubmodule, fun h => S.apply_mem_toSubmodule (φ h)⟩
  let A' : T.toRepresentation.IntertwiningMap (ρ.comp φ) :=
    ⟨A.toLinearMap, fun h => A.isIntertwining' (φ h)⟩
  exact ⟨T, A', hA⟩

/-- The invariant preimage of a subrepresentation under an intertwiner. -/
def subrepresentationPreimage {ρ : Representation k G U} {σ : Representation k G V}
    (A : ρ.IntertwiningMap σ) (S : Subrepresentation σ) : Subrepresentation ρ where
  toSubmodule := S.toSubmodule.comap A.toLinearMap
  apply_mem_toSubmodule g := by
    intro x hx
    change A (ρ g x) ∈ S.toSubmodule
    rw [A.isIntertwining]
    exact S.apply_mem_toSubmodule g hx

/-- The intertwiner induced by a map into an invariant preimage. -/
def subrepresentationPreimageMap {ρ : Representation k G U} {σ : Representation k G V}
    (A : ρ.IntertwiningMap σ) (S : Subrepresentation σ) :
    (subrepresentationPreimage A S).toRepresentation.IntertwiningMap S.toRepresentation where
  toLinearMap := A.toLinearMap.restrict (fun x hx => hx)
  isIntertwining' g := by
    ext x
    change A (ρ g x.val) = σ g (A x.val)
    exact congrArg (fun f : U →ₗ[k] V => f x.val) (A.isIntertwining' g)

/-- Restriction to a preimage remains surjective when the original map is
surjective. -/
theorem subrepresentationPreimageMap_surjective {ρ : Representation k G U}
    {σ : Representation k G V} (A : ρ.IntertwiningMap σ) (hA : Function.Surjective A)
    (S : Subrepresentation σ) : Function.Surjective (subrepresentationPreimageMap A S) := by
  intro y
  obtain ⟨x, hx⟩ := hA y.val
  refine ⟨⟨x, ?_⟩, ?_⟩
  · change A x ∈ S.toSubmodule
    rw [hx]
    exact y.property
  · apply Subtype.ext
    exact hx

/-- Subquotient occurrence is transitive, also without semisimplicity. -/
theorem IsSubquotient.trans {ρ : Representation k G U} {σ : Representation k G V}
    {τ : Representation k G W} (hρ : IsSubquotient ρ σ) (hσ : IsSubquotient σ τ) :
    IsSubquotient ρ τ := by
  obtain ⟨S, q, hq⟩ := hρ
  obtain ⟨T, p, hp⟩ := hσ
  let R := subrepresentationPreimage p S
  let b := subrepresentationPreimageMap p S
  let a := q.comp b
  have ha : Function.Surjective a := hq.comp (subrepresentationPreimageMap_surjective p hp S)
  let j := (subrepresentationInclusion T).comp (subrepresentationInclusion R)
  have hj : Function.Injective j := Subtype.val_injective.comp Subtype.val_injective
  let e := intertwinerRangeEquiv j hj
  refine ⟨j.range, a.comp e.symm.toIntertwiningMap, ?_⟩
  exact ha.comp e.symm.surjective

end FiniteGeneralLinear
