module

public import FiniteGeneralLinear.FiniteGroup.Constituents.CommonJacquet
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.LinearAlgebra.Projection

/-!
# The endomorphism criterion for irreducibility

For a semisimple module, an endomorphism space of dimension one forces
simplicity. Applied to finite groups in characteristic zero, this is the
irreducibility criterion used after Theorem 3.18.

## References

- Related endomorphism and multiplicity criterion: Carmon2023, §2.1,
representation-theory
  preliminaries, and Theorem 3.15 (Hom-space multiplicities); Math738Lectures, Chapter 2,
  “Harmonic analysis for finite groups.”
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped MonoidAlgebra

/-- A semisimple module with only scalar endomorphisms is simple. -/
theorem isSimpleModule_of_finrank_end_eq_one {k R M : Type*} [Field k] [Ring R]
    [Algebra k R] [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    [Nontrivial M] [IsSemisimpleModule R M]
    (hdim : Module.finrank k (Module.End R M) = 1) : IsSimpleModule R M := by
  rw [isSimpleModule_iff]
  apply IsSimpleOrder.of_forall_eq_top
  intro p hp
  obtain ⟨q, hpq⟩ := exists_isCompl p
  let e : Module.End R M := p.projection q hpq
  have he : e ≠ 0 := by
    obtain ⟨v, hv, hv0⟩ := p.ne_bot_iff.mp hp
    intro hz
    have hv' := congrArg (fun f : Module.End R M => f v) hz
    rw [show e v = v from p.projection_apply_of_mem_left hpq hv] at hv'
    exact hv0 hv'
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' e he).mp hdim (LinearMap.id : Module.End R M)
  apply top_unique
  intro v _
  have hv := congrArg (fun f : Module.End R M => f v) hc
  change c • e v = v at hv
  rw [← hv]
  exact Submodule.smul_of_tower_mem p c (p.projection_apply_mem hpq v)

variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- For finite groups in characteristic zero, endomorphism dimension one implies irreducibility. -/
theorem irreducible_of_finrank_end_eq_one [Finite G] [CharZero k]
    (ρ : Representation k G V) (hdim : Module.finrank k (ρ.IntertwiningMap ρ) = 1) :
    Representation.IsIrreducible ρ := by
  cases subsingleton_or_nontrivial V with
  | inl h =>
    let := h
    have : Subsingleton (ρ.IntertwiningMap ρ) :=
      ⟨fun A B => Representation.IntertwiningMap.ext (Subsingleton.elim _ _)⟩
    have hz := Module.finrank_eq_zero_of_subsingleton (R := k) (M := ρ.IntertwiningMap ρ)
    omega
  | inr h =>
    let := h
    let : Nontrivial ρ.asModule := ρ.asModuleEquiv.toEquiv.nontrivial
    let : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    apply (Representation.irreducible_iff_isSimpleModule_asModule ρ).mpr
    apply isSimpleModule_of_finrank_end_eq_one (k := k)
    rw [← (Representation.IntertwiningMap.equivLinearMapAsModule ρ ρ).finrank_eq]
    exact hdim

/-- The endomorphism criterion over an algebraically closed characteristic-zero field. -/
theorem irreducible_iff_finrank_end_eq_one [Finite G] [CharZero k] [IsAlgClosed k]
    [Module.Finite k V] (ρ : Representation k G V) :
    Representation.IsIrreducible ρ ↔ Module.finrank k (ρ.IntertwiningMap ρ) = 1 :=
  ⟨fun h => by let := h; exact Representation.IsIrreducible.finrank_intertwiningMap_self ρ,
    irreducible_of_finrank_end_eq_one ρ⟩

open Classical in
/-- Schur's zero-or-one formula on unbundled representation spaces. -/
theorem finrank_intertwining_irreducible [IsAlgClosed k]
    [Module.Finite k V] [Module.Finite k W]
    (ρ : Representation k G V) (σ : Representation k G W)
    [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ] :
    Module.finrank k (ρ.IntertwiningMap σ) = if Nonempty (ρ.Equiv σ) then 1 else 0 := by
  classical
  cases isEmpty_or_nonempty (ρ.Equiv σ) with
  | inl h =>
    let := h
    simpa [Module.finrank_eq_zero_of_subsingleton] using h
  | inr h =>
    let e := Classical.choice h
    let t : ρ.IntertwiningMap σ ≃ₗ[k] ρ.IntertwiningMap ρ :=
      { toFun := fun A => e.symm.toIntertwiningMap.comp A
        invFun := fun A => e.toIntertwiningMap.comp A
        map_add' := by intros; ext v; simp
        map_smul' := by intros; ext v; simp
        left_inv := by intro A; ext v; exact e.apply_symm_apply (A v)
        right_inv := by intro A; ext v; exact e.symm_apply_apply (A v) }
    rw [t.finrank_eq, Representation.IsIrreducible.finrank_intertwiningMap_self]
    simp [h]

end FiniteGeneralLinear
