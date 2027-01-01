module

public import FiniteGeneralLinear.FiniteGroup.Representations.RepresentationEquivalences
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.RepresentationTheory.Rep.Basic

/-!
# Irreducible representation classes in arbitrary characteristic

Ordinary characters need not distinguish irreducible representations when
the group order is zero in the coefficient field. For modular cuspidal
support, this file instead uses mathlib's isomorphism-class quotient of the
category of representations, retaining precisely its finite-dimensional
irreducible classes. Matrix realizations provide representatives in a fixed
universe.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open CategoryTheory

universe u v w z

/-- An isomorphism class containing a finite-dimensional irreducible
representation. Unlike a character index, this is valid in every
coefficient characteristic. -/
def IrreducibleRepresentationClass (k : Type u) (G : Type v) [Field k] [Group G] :=
  {c : Quotient (isIsomorphicSetoid (Rep.{u} k G)) //
    ∃ R : Rep.{u} k G, Module.Finite k R ∧ Representation.IsIrreducible R.ρ ∧
      Quotient.mk (isIsomorphicSetoid _) R = c}

namespace IrreducibleRepresentationClass

variable {k : Type u} {G : Type v} [Field k] [Group G]

/-- A chosen finite-dimensional irreducible representative of a class. -/
def representative (c : IrreducibleRepresentationClass k G) : Rep.{u} k G :=
  c.property.choose

instance (c : IrreducibleRepresentationClass k G) : Module.Finite k c.representative :=
  c.property.choose_spec.1

/-- The chosen representative as an unbundled representation. -/
abbrev representation (c : IrreducibleRepresentationClass k G) := c.representative.ρ

instance (c : IrreducibleRepresentationClass k G) : Representation.IsIrreducible c.representation :=
  c.property.choose_spec.2.1

theorem representative_class (c : IrreducibleRepresentationClass k G) :
    Quotient.mk (isIsomorphicSetoid _) c.representative = c.val :=
  c.property.choose_spec.2.2

/-- A finite-dimensional irreducible representation determines its actual
isomorphism class, using a finite-basis realization. -/
def ofRepresentation {V : Type w} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (ρ : Representation k G V) [Representation.IsIrreducible ρ] :
    IrreducibleRepresentationClass k G := by
  let e := (Module.finBasis k V).equivFun
  let ρ' := transportRepresentation ρ e
  have hρ' : Representation.IsIrreducible ρ' :=
    (irreducible_equiv_iff (transportRepresentationEquiv ρ e)).mp inferInstance
  exact ⟨Quotient.mk (isIsomorphicSetoid _) (Rep.of ρ'), ⟨Rep.of ρ', inferInstance, hρ', rfl⟩⟩

/-- Two finite-dimensional irreducibles determine the same class exactly
when the representations are isomorphic. -/
theorem ofRepresentation_eq_iff {V : Type w} {W : Type z}
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup W] [Module k W] [Module.Finite k W]
    (ρ : Representation k G V) (τ : Representation k G W)
    [Representation.IsIrreducible ρ] [Representation.IsIrreducible τ] :
    ofRepresentation ρ = ofRepresentation τ ↔ Nonempty (ρ.Equiv τ) := by
  let eρ := transportRepresentationEquiv ρ (Module.finBasis k V).equivFun
  let eτ := transportRepresentationEquiv τ (Module.finBasis k W).equivFun
  constructor
  · intro h
    have hq := congrArg Subtype.val h
    obtain ⟨i⟩ := Quotient.exact hq
    let e := Representation.equivOfIso i
    exact ⟨eρ.trans (e.trans eτ.symm)⟩
  · rintro ⟨e⟩
    apply Subtype.ext
    apply Quotient.sound
    exact ⟨Rep.mkIso (eρ.symm.trans (e.trans eτ))⟩

/-- Taking the class of the chosen representative recovers the original
class. -/
theorem ofRepresentation_representation (c : IrreducibleRepresentationClass k G) :
    ofRepresentation c.representation = c := by
  apply Subtype.ext
  rw [← representative_class c]
  apply Quotient.sound
  exact ⟨(Rep.mkIso (transportRepresentationEquiv c.representation
    (Module.finBasis k c.representative).equivFun)).symm⟩

end IrreducibleRepresentationClass

end FiniteGeneralLinear
