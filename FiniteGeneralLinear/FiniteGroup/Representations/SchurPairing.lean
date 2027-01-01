module

public import FiniteGeneralLinear.FiniteGroup.Representations.CentralCharacter
public import FiniteGeneralLinear.FiniteGroup.Constituents.Constituents
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Schur's lemma for bilinear pairings and central characters of duals

## References

- Related Schur pairing and Frobenius reciprocity: Carmon2023, §2.1,
Theorem 2.5; Theorem 3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V : Type*} [Field k] [IsAlgClosed k] [Group G]
  [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- An invariant pairing of an irreducible representation with its dual is evaluation
times a scalar. No choice of an invariant inner product is required.
-/
theorem invariantPairing_eq_smul_eval (ρ : Representation k G V) [Representation.IsIrreducible ρ]
    (B : V →ₗ[k] Module.Dual k V →ₗ[k] k)
    (hB : ∀ g v φ, B (ρ g v) (ρ.dual g φ) = B v φ) :
    ∃ c : k, ∀ v φ, B v φ = c * φ v := by
  let A := (Module.evalEquiv k V).symm.toLinearMap.comp B
  have hA (v φ) : φ (A v) = B v φ := Module.apply_evalEquiv_symm_apply k V φ (B v)
  let T : ρ.IntertwiningMap ρ := {
    toLinearMap := A
    isIntertwining' g := by
      apply LinearMap.ext
      intro v
      apply Module.eval_apply_injective k
      apply LinearMap.ext
      intro φ
      change φ (A (ρ g v)) = φ (ρ g (A v))
      rw [hA]
      have he := hB g v (ρ.dual g⁻¹ φ)
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
        Module.End.one_apply] at he
      calc
        B (ρ g v) φ = B v (ρ.dual g⁻¹ φ) := he
        _ = (ρ.dual g⁻¹ φ) (A v) := (hA _ _).symm
        _ = φ (ρ g (A v)) := by
          simp only [Representation.dual_apply, Module.Dual.transpose_apply,
            LinearMap.comp_apply, inv_inv] }
  obtain ⟨c, hc⟩ := Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ) |>.surjective T
  refine ⟨c, fun v φ => ?_⟩
  have he := congrArg (fun C : ρ.IntertwiningMap ρ => φ (C v)) hc
  change φ (c • v) = φ (A v) at he
  simpa only [map_smul, smul_eq_mul, hA] using he.symm

/-- If restriction to a subgroup is irreducible, every subgroup-invariant pairing
with the dual is already invariant under the full group.
-/
theorem invariantPairing_of_irreducible_restriction
    (ρ : Representation k G V) (H : Subgroup G)
    [Representation.IsIrreducible (ρ.comp H.subtype)]
    (B : V →ₗ[k] Module.Dual k V →ₗ[k] k)
    (hB : ∀ h : H, ∀ v φ, B (ρ h.val v) (ρ.dual h.val φ) = B v φ) :
    ∀ g v φ, B (ρ g v) (ρ.dual g φ) = B v φ := by
  have hB' : ∀ h v φ, B ((ρ.comp H.subtype) h v)
      (Representation.dual (ρ.comp H.subtype) h φ) = B v φ := hB
  obtain ⟨c, hc⟩ := invariantPairing_eq_smul_eval (ρ.comp H.subtype) B hB'
  intro g v φ
  rw [hc, hc]
  simp only [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
    ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

/-- Contragredience inverts the central character. -/
theorem centralCharacterAlong_dual {Z : Type*} [Group Z]
    (ρ : Representation k G V) [Representation.IsIrreducible ρ]
    [Representation.IsIrreducible ρ.dual]
    (z : Z →* G) (hz : ∀ a g, z a * g = g * z a) (a : Z) :
    (centralCharacterAlong ρ.dual z hz a : k) = (centralCharacterAlong ρ z hz a⁻¹ : k) := by
  let := irreducible_nontrivial ρ
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hv
  have he := congrArg (fun A : Module.End k (Module.Dual k V) => A φ v)
    (centralCharacterAlong_action ρ.dual z hz a)
  have ha := centralCharacterAlong_action ρ z hz a⁻¹
  change φ (ρ (z a)⁻¹ v) = (centralCharacterAlong ρ.dual z hz a : k) * φ v at he
  rw [← map_inv z, ha] at he
  simp only [LinearMap.smul_apply, Module.End.one_apply, map_smul, smul_eq_mul] at he
  exact mul_right_cancel₀ hφ he.symm

end FiniteGeneralLinear
