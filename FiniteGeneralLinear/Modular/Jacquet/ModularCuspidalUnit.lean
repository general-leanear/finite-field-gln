module

public import FiniteGeneralLinear.Modular.Jacquet.ModularParabolicAdjunction

/-!
# Detecting noncuspidality in nondefining characteristic

The modular Jacquet adjunction constructs the canonical map from a
representation into the induction of its Jacquet module. For an irreducible
representation this map embeds it whenever the corresponding Jacquet module
is nonzero. This is the first reduction in the cuspidal-support argument.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F k V : Type*} [Field F] [Finite F] [Field k]
  [AddCommGroup V] [Module k V] {n : ℕ}

/-- The canonical map into the induction of the parabolic Jacquet module. -/
def modularParabolicJacquetUnit (μ : Composition n) (hq : (Nat.card F : k) ≠ 0)
    (ρ : Representation k (GeneralLinear n F) V) :
    ρ.IntertwiningMap (parabolicInduction μ (parabolicJacquet μ ρ)) :=
  (modularParabolicAdjunction μ hq ρ (parabolicJacquet μ ρ)).symm
    (Representation.IntertwiningMap.id (parabolicJacquet μ ρ))

/-- The canonical map is zero exactly when the Jacquet module is zero. -/
theorem modularParabolicJacquetUnit_eq_zero_iff (μ : Composition n)
    (hq : (Nat.card F : k) ≠ 0) (ρ : Representation k (GeneralLinear n F) V) :
    modularParabolicJacquetUnit μ hq ρ = 0 ↔ jacquet ρ (unipotentRadical μ) 1 = ⊥ := by
  rw [← parabolicJacquetSpace_eq]
  constructor
  · intro h
    have he : Representation.IntertwiningMap.id (parabolicJacquet μ ρ) = 0 :=
      (LinearEquiv.map_eq_zero_iff
        (modularParabolicAdjunction μ hq ρ (parabolicJacquet μ ρ)).symm).mp h
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hz := congrArg (fun A : Representation.IntertwiningMap
      (parabolicJacquet μ ρ) (parabolicJacquet μ ρ) => A ⟨v, hv⟩) he
    exact congrArg Subtype.val hz
  · intro h
    apply (LinearEquiv.map_eq_zero_iff
      (modularParabolicAdjunction μ hq ρ (parabolicJacquet μ ρ))).mp
    rw [modularParabolicJacquetUnit, LinearEquiv.apply_symm_apply]
    apply Representation.IntertwiningMap.ext
    ext v
    have hv := v.property
    change v.val ∈ ParabolicJacquetSpace μ ρ at hv
    exact ((Submodule.eq_bot_iff _).mp h) v.val hv

/-- Cuspidality is equivalent to vanishing of all proper parabolic units. -/
theorem isCuspidal_iff_modularParabolicJacquetUnit_eq_zero
    (hq : (Nat.card F : k) ≠ 0) (ρ : Representation k (GeneralLinear n F) V) :
    IsCuspidal ρ ↔ ∀ μ : Composition n, 1 < μ.length → modularParabolicJacquetUnit μ hq ρ = 0 := by
  simp only [IsCuspidal, modularParabolicJacquetUnit_eq_zero_iff]

/-- Every noncuspidal irreducible representation embeds in a proper
parabolic induction, also in modular nondefining characteristic. -/
theorem exists_injective_modularParabolicJacquetUnit_of_not_cuspidal
    (hq : (Nat.card F : k) ≠ 0) (ρ : Representation k (GeneralLinear n F) V)
    [Representation.IsIrreducible ρ] (hρ : ¬ IsCuspidal ρ) :
    ∃ μ : Composition n, 1 < μ.length ∧
      Function.Injective (modularParabolicJacquetUnit μ hq ρ) := by
  rw [isCuspidal_iff_modularParabolicJacquetUnit_eq_zero hq] at hρ
  push Not at hρ
  obtain ⟨μ, hμ, hunit⟩ := hρ
  exact ⟨μ, hμ, (Representation.IsIrreducible.injective_or_eq_zero _).resolve_right hunit⟩

end FiniteGeneralLinear
