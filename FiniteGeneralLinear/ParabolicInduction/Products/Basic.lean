module

public import FiniteGeneralLinear.Core.MatrixGroups
public import FiniteGeneralLinear.FiniteGroup.Induction.Induction
public import FiniteGeneralLinear.FiniteGroup.Induction.InductionProperties
public import FiniteGeneralLinear.FiniteGroup.Jacquet.Jacquet
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorProduct

/-!
# Parabolic induction (§3) and cuspidality (§3.3)

Inflation is composition with the concrete diagonal-block homomorphism.
For a tensor product representation of the block groups this is exactly
Definition 3.1. The binary tensor-product case is provided explicitly.

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

namespace FiniteGeneralLinear

open scoped TensorProduct

variable {F k V : Type*} [Field F] [CommRing k] [AddCommGroup V] [Module k V]
  {n : ℕ}

/-- The product of the general linear groups of the blocks. -/
abbrev LeviGroup (μ : Composition n) := ∀ i : Fin μ.length, GeneralLinear (μ.blocksFun i) F

/-- Inflation from the Levi quotient, trivial on the unipotent radical. -/
def inflate (μ : Composition n) (σ : Representation k (LeviGroup (F := F) μ) V) :
    Representation k (parabolic (F := F) μ) V := σ.comp (leviProjection μ)

theorem inflate_trivial_on_kernel (μ : Composition n)
    (σ : Representation k (LeviGroup (F := F) μ) V)
    (u : (leviProjection (F := F) μ).ker) : inflate μ σ u = 1 := by
  change σ (leviProjection μ u) = 1
  rw [u.property, σ.map_one]

/-- Definition 3.1: induce the inflated Levi representation to `GL_n`. -/
abbrev parabolicInduction (μ : Composition n)
    (σ : Representation k (LeviGroup (F := F) μ) V) :=
  induced (parabolic μ) (inflate μ σ)

/-- The underlying space of parabolic induction. -/
abbrev ParabolicInductionSpace (μ : Composition n)
    (σ : Representation k (LeviGroup (F := F) μ) V) :=
  InducedSpace (parabolic μ) (inflate μ σ)

/-- Parabolic induction preserves binary direct sums. -/
noncomputable def parabolicInductionDirectSum {W : Type*} [AddCommGroup W] [Module k W]
    (μ : Composition n) (ρ : Representation k (LeviGroup (F := F) μ) V)
    (σ : Representation k (LeviGroup (F := F) μ) W) :
    (parabolicInduction μ (ρ.prod σ)).Equiv
      ((parabolicInduction μ ρ).prod (parabolicInduction μ σ)) :=
  coindProduct (parabolic μ).subtype (inflate μ ρ) (inflate μ σ)

/-- Proposition 3.2, after pulling the tensor factors back to the Levi group. -/
noncomputable def parabolicTensorDirectSum {W U : Type*}
    [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
    (μ : Composition n) (ρ : Representation k (LeviGroup (F := F) μ) V)
    (σ : Representation k (LeviGroup (F := F) μ) W)
    (τ : Representation k (LeviGroup (F := F) μ) U) :
    (parabolicInduction μ (ρ.tprod (σ.prod τ))).Equiv
      ((parabolicInduction μ (ρ.tprod σ)).prod (parabolicInduction μ (ρ.tprod τ))) :=
  inducedTensorProductDirectSum (parabolic μ).subtype (inflate μ ρ) (inflate μ σ) (inflate μ τ)

/-- Definition 3.1 for the actual family `π₁,…,πᵣ` of block representations. -/
noncomputable def parabolicProduct (μ : Composition n) {W : Fin μ.length → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    (π : ∀ i, Representation k (GeneralLinear (μ.blocksFun i) F) (W i)) :=
  parabolicInduction μ (externalTensorFamily π)

/-- Definition 3.17: every proper standard Jacquet module vanishes.
The condition `1 < μ.length` also handles degree zero without a spurious test
against the empty composition. -/
def IsCuspidal (ρ : Representation k (GeneralLinear n F) V) : Prop :=
  ∀ μ : Composition n, 1 < μ.length → jacquet ρ (unipotentRadical μ) 1 = ⊥

/-- A degree-one representation is cuspidal: there is no proper parabolic. -/
theorem isCuspidal_degree_one (ρ : Representation k (GeneralLinear 1 F) V) :
    IsCuspidal ρ := by
  intro μ hμ
  have := μ.length_le
  omega

theorem isCuspidal_iff_no_fixed_vectors (ρ : Representation k (GeneralLinear n F) V) :
    IsCuspidal ρ ↔ ∀ μ : Composition n, 1 < μ.length →
      ∀ v : V, (∀ u : unipotentRadical (F := F) μ, ρ u v = v) → v = 0 := by
  simp only [IsCuspidal, Submodule.eq_bot_iff, mem_jacquet, MonoidHom.one_apply,
    Units.val_one, one_smul]

end FiniteGeneralLinear
