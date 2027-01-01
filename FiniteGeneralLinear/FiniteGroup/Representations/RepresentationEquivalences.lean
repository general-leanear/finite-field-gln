module

public import FiniteGeneralLinear.FiniteGroup.Representations.SchurCriterion
public import FiniteGeneralLinear.FiniteGroup.Representations.EquivalencePullback

/-! # Changing coordinates in a representation

## References

- Related equivalence criteria for finite-group representations:
Carmon2023, §2.1, Theorems
  2.5–2.7; Theorem 3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped MonoidAlgebra

variable {k G V W : Type*} [Field k] [Monoid G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Transport a representation along a linear equivalence. -/
def transportRepresentation (ρ : Representation k G V) (e : V ≃ₗ[k] W) : Representation k G W :=
  e.conjRingEquiv.toMonoidHom.comp ρ

/-- The coordinate change is an equivalence of representations. -/
def transportRepresentationEquiv (ρ : Representation k G V) (e : V ≃ₗ[k] W) :
    ρ.Equiv (transportRepresentation ρ e) :=
  Representation.Equiv.mk e (by
    intro g
    ext v
    change e (ρ g v) = e (ρ g (e.symm (e v)))
    rw [e.symm_apply_apply])

/-- A representation equivalence is an equivalence of the associated group-algebra modules. -/
def representationModuleEquiv {ρ : Representation k G V} {σ : Representation k G W}
    (e : ρ.Equiv σ) : ρ.asModule ≃ₗ[k[G]] σ.asModule :=
  LinearEquiv.ofBijective
    (Representation.IntertwiningMap.equivLinearMapAsModule ρ σ e.toIntertwiningMap) e.bijective

/-- Irreducibility is preserved under equivalence. -/
theorem irreducible_equiv_iff {ρ : Representation k G V} {σ : Representation k G W}
    (e : ρ.Equiv σ) : Representation.IsIrreducible ρ ↔ Representation.IsIrreducible σ := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule,
    Representation.irreducible_iff_isSimpleModule_asModule]
  exact (representationModuleEquiv e).isSimpleModule_iff

/-- Relabeling the group preserves the lattice of subrepresentations. -/
def subrepresentationCompEquiv {H : Type*} [Monoid H] (e : H ≃* G)
    (ρ : Representation k G V) :
    Subrepresentation ρ ≃o Subrepresentation (ρ.comp e.toMonoidHom) where
  toFun S := ⟨S.toSubmodule, fun h => S.apply_mem_toSubmodule (e h)⟩
  invFun T := ⟨T.toSubmodule, fun g v hv => by
    simpa using T.apply_mem_toSubmodule (e.symm g) hv⟩
  left_inv S := by cases S; rfl
  right_inv T := by cases T; rfl
  map_rel_iff' := Iff.rfl

/-- Irreducibility is unchanged when the acting group is replaced by an isomorphic group. -/
theorem irreducible_comp_groupEquiv_iff {H : Type*} [Monoid H] (e : H ≃* G)
    (ρ : Representation k G V) :
    Representation.IsIrreducible ρ ↔
      Representation.IsIrreducible (ρ.comp e.toMonoidHom) :=
  (subrepresentationCompEquiv e ρ).isSimpleOrder_iff

/-- Exchange the two indices of a dependent product of groups. -/
def piCommGroup {ι κ : Type*} (H : ι → κ → Type*) [∀ i j, Group (H i j)] :
    (∀ i j, H i j) ≃* (∀ j i, H i j) where
  __ := Equiv.piComm H
  map_mul' _ _ := rfl

/-- Equivalences on two factors give an equivalence of their direct sums. -/
def representationProdEquiv {U U' : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup U'] [Module k U']
    {ρ : Representation k G V} {ρ' : Representation k G W}
    {σ : Representation k G U} {σ' : Representation k G U'}
    (e : ρ.Equiv ρ') (f : σ.Equiv σ') : (ρ.prod σ).Equiv (ρ'.prod σ') :=
  Representation.Equiv.mk (e.toLinearEquiv.prodCongr f.toLinearEquiv) (by
    intro g
    apply LinearMap.ext
    intro v
    apply Prod.ext
    · exact congrArg (fun A : V →ₗ[k] W => A v.1) (e.isIntertwining' g)
    · exact congrArg (fun A : U →ₗ[k] U' => A v.2) (f.isIntertwining' g))

end FiniteGeneralLinear
