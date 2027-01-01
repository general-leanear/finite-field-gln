module

public import FiniteGeneralLinear.FiniteGroup.Jacquet.JacquetAdjunction
public import FiniteGeneralLinear.Core.LeviDecomposition
public import FiniteGeneralLinear.ParabolicInduction.CuspidalData.CuspidalVanishing
public import Mathlib.RepresentationTheory.Irreducible

/-!
# Parabolic Jacquet adjunction and the cuspidality criterion

The Jacquet space carries the action of the concrete Levi quotient. Averaging
and Frobenius reciprocity identify maps into parabolic induction with maps out
of this representation. In particular, a noncuspidal irreducible representation
embeds into a proper parabolic induction.

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F k V W : Type*} [Field F] [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {n : ℕ}

/-- The fixed space used for Jacquet restriction to a standard Levi. -/
abbrev ParabolicJacquetSpace (μ : Composition n)
    (ρ : Representation k (GeneralLinear n F) V) :=
  Representation.invariants ((ρ.comp (parabolic μ).subtype).comp (leviProjection μ).ker.subtype)

/-- The Levi representation on the unipotent-fixed space. -/
abbrev parabolicJacquet (μ : Composition n)
    (ρ : Representation k (GeneralLinear n F) V) :
    Representation k (LeviGroup (F := F) μ) (ParabolicJacquetSpace μ ρ) :=
  splitJacquet (leviProjection μ) (leviSection μ) (ρ.comp (parabolic μ).subtype)

/-- The kernel formulation is the actual ambient unipotent Jacquet space. -/
theorem parabolicJacquetSpace_eq (μ : Composition n)
    (ρ : Representation k (GeneralLinear n F) V) :
    ParabolicJacquetSpace μ ρ = jacquet ρ (unipotentRadical μ) 1 := by
  unfold ParabolicJacquetSpace
  rw [← jacquet_trivial, jacquet_trivial_map]
  rfl

variable [Finite F] [CharZero k]

/-- The parabolic form of Frobenius reciprocity, including Jacquet restriction. -/
def parabolicAdjunction (μ : Composition n)
    (ρ : Representation k (GeneralLinear n F) V)
    (σ : Representation k (LeviGroup (F := F) μ) W) :
    ρ.IntertwiningMap (parabolicInduction μ σ) ≃ₗ[k]
      Representation.IntertwiningMap (parabolicJacquet μ ρ) σ := by
  let := Fintype.ofFinite (leviProjection (F := F) μ).ker
  exact (inductionHomEquiv ρ (inflate μ σ)).trans
    (splitJacquetAdjunction (leviProjection μ) (leviSection μ)
      (leviProjection_section μ) (ρ.comp (parabolic μ).subtype) σ)

/-- The canonical map from a representation into the induction of its Jacquet module. -/
def parabolicJacquetUnit (μ : Composition n)
    (ρ : Representation k (GeneralLinear n F) V) :
    ρ.IntertwiningMap (parabolicInduction μ (parabolicJacquet μ ρ)) :=
  (parabolicAdjunction μ ρ (parabolicJacquet μ ρ)).symm
    (Representation.IntertwiningMap.id (parabolicJacquet μ ρ))

/-- The canonical map vanishes precisely when the corresponding Jacquet space vanishes. -/
theorem parabolicJacquetUnit_eq_zero_iff (μ : Composition n)
    (ρ : Representation k (GeneralLinear n F) V) :
    parabolicJacquetUnit μ ρ = 0 ↔ jacquet ρ (unipotentRadical μ) 1 = ⊥ := by
  rw [← parabolicJacquetSpace_eq]
  constructor
  · intro h
    have he : Representation.IntertwiningMap.id (parabolicJacquet μ ρ) = 0 :=
      (LinearEquiv.map_eq_zero_iff (parabolicAdjunction μ ρ (parabolicJacquet μ ρ)).symm).mp h
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hz := congrArg (fun A : Representation.IntertwiningMap
      (parabolicJacquet μ ρ) (parabolicJacquet μ ρ) => A ⟨v, hv⟩) he
    exact congrArg Subtype.val hz
  · intro h
    apply (LinearEquiv.map_eq_zero_iff
      (parabolicAdjunction μ ρ (parabolicJacquet μ ρ))).mp
    rw [parabolicJacquetUnit, LinearEquiv.apply_symm_apply]
    apply Representation.IntertwiningMap.ext
    ext v
    have hv := v.property
    change v.val ∈ ParabolicJacquetSpace μ ρ at hv
    exact ((Submodule.eq_bot_iff _).mp h) v.val hv

/-- The characterization after Definition 3.17, using the canonical inducing data. -/
theorem isCuspidal_iff_parabolicJacquetUnit_eq_zero
    (ρ : Representation k (GeneralLinear n F) V) :
    IsCuspidal ρ ↔ ∀ μ : Composition n, 1 < μ.length → parabolicJacquetUnit μ ρ = 0 := by
  simp only [IsCuspidal, parabolicJacquetUnit_eq_zero_iff]

/-- Every noncuspidal irreducible representation embeds in a proper parabolic induction. -/
theorem exists_injective_parabolicJacquetUnit_of_not_cuspidal
    (ρ : Representation k (GeneralLinear n F) V) [Representation.IsIrreducible ρ]
    (hρ : ¬ IsCuspidal ρ) :
    ∃ μ : Composition n, 1 < μ.length ∧ Function.Injective (parabolicJacquetUnit μ ρ) := by
  rw [isCuspidal_iff_parabolicJacquetUnit_eq_zero] at hρ
  push Not at hρ
  obtain ⟨μ, hμ, hunit⟩ := hρ
  exact ⟨μ, hμ, (Representation.IsIrreducible.injective_or_eq_zero _).resolve_right hunit⟩

end FiniteGeneralLinear
