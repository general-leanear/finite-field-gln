module

public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.Averaging
public import FiniteGeneralLinear.FiniteGroup.Induction.Induction

/-!
# Vanishing of intertwining maps detected by Jacquet spaces

A representation with no fixed vectors has no maps from a representation with
trivial action. Finite-group averaging gives the converse direction for maps to
a representation with trivial action. These apply to proper parabolic kernels
when proving cuspidality statements.

## References

- Carmon2023, §3.17 (cuspidality as vanishing of proper Jacquet
spaces); Math738Lectures, Chapter
  4, “Cuspidal representations.”
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (ρ : Representation k G V) (σ : Representation k G W)

/-- A map from a trivial representation lands in the fixed space. -/
theorem intertwiner_eq_zero_of_trivial_source (H : Subgroup G)
    (hρ : ∀ h : H, ρ h = 1) (hσ : jacquet σ H 1 = ⊥)
    (A : ρ.IntertwiningMap σ) : A = 0 := by
  apply Representation.IntertwiningMap.ext
  ext v
  have hv : A v ∈ jacquet σ H 1 := by
    intro h
    have he := congrArg (fun L : V →ₗ[k] W => L v) (A.isIntertwining' h.val)
    change A (ρ h v) = σ h (A v) at he
    rw [hρ h] at he
    simpa using he.symm
  rw [hσ] at hv
  exact hv

/-- Averaging proves vanishing of maps to a representation trivial on `H`. -/
theorem intertwiner_eq_zero_of_trivial_target [CharZero k] (H : Subgroup G) [Finite H]
    (hρ : jacquet ρ H 1 = ⊥) (hσ : ∀ h : H, σ h = 1)
    (A : ρ.IntertwiningMap σ) : A = 0 := by
  let := Fintype.ofFinite H
  have hfixed : Representation.invariants (ρ.comp H.subtype) = ⊥ := by
    rw [← jacquet_trivial, hρ]
  apply Representation.IntertwiningMap.ext
  ext v
  have hmean : sumAction (ρ.comp H.subtype) v = 0 := by
    have hm := sumAction_mem_invariants (ρ.comp H.subtype) v
    rw [hfixed] at hm
    exact hm
  have hcomm (h : H) : A (ρ h v) = A v := by
    rw [A.isIntertwining, hσ h]
    rfl
  have he := congrArg A hmean
  simp only [sumAction_apply, map_sum, map_zero, MonoidHom.comp_apply, Subgroup.subtype_apply,
    hcomm, Finset.sum_const, Finset.card_univ] at he
  have hc : (Fintype.card H : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← Nat.cast_smul_eq_nsmul k] at he
  exact (smul_eq_zero.mp he).resolve_left hc

variable {H : Subgroup G} (τ : Representation k H W)

/-- Evaluation at the identity in the Frobenius reciprocity map. -/
def inductionEvaluation (A : ρ.IntertwiningMap (induced H τ)) :
    Representation.IntertwiningMap (ρ.comp H.subtype) τ where
  toLinearMap :=
    { toFun := fun v => (A v).val 1
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  isIntertwining' h := by
    ext v
    change (A (ρ h v)).val 1 = τ h ((A v).val 1)
    rw [A.isIntertwining]
    change (A v).val (1 * h) = τ h ((A v).val 1)
    simpa using (A v).property h 1

/-- Evaluation at the identity determines the entire equivariant map into induction. -/
theorem inductionEvaluation_injective : Function.Injective (inductionEvaluation ρ τ) := by
  intro A B h
  apply Representation.IntertwiningMap.ext
  ext v g
  change (A v).val g = (B v).val g
  have he := congrArg (fun L : Representation.IntertwiningMap (ρ.comp H.subtype) τ =>
    L (ρ g v)) h
  change (A (ρ g v)).val 1 = (B (ρ g v)).val 1 at he
  rw [A.isIntertwining, B.isIntertwining] at he
  change (A v).val (1 * g) = (B v).val (1 * g) at he
  simpa only [one_mul] using he

/-- The inverse of evaluation in Frobenius reciprocity, on representation spaces. -/
def inductionLift (A : Representation.IntertwiningMap (ρ.comp H.subtype) τ) :
    ρ.IntertwiningMap (induced H τ) where
  toLinearMap :=
    { toFun v := ⟨fun g => A (ρ g v), by
        intro h g
        change A (ρ (h.val * g) v) = τ h (A (ρ g v))
        rw [map_mul, Module.End.mul_apply]
        exact congrArg (fun f : V →ₗ[k] W => f (ρ g v)) (A.isIntertwining' h)⟩
      map_add' := by intros; ext g; simp
      map_smul' := by intros; ext g; simp }
  isIntertwining' g := by
    ext v x
    change A (ρ x (ρ g v)) = A (ρ (x * g) v)
    simp

/-- Frobenius reciprocity on unbundled spaces in independently varying universes.
For bundled `Rep` objects, `frobeniusReciprocity` directly uses mathlib's
`Rep.resCoindHomEquiv`; that categorical equivalence requires a common universe. -/
def inductionHomEquiv :
    ρ.IntertwiningMap (induced H τ) ≃ₗ[k]
      Representation.IntertwiningMap (ρ.comp H.subtype) τ where
  toFun := inductionEvaluation ρ τ
  invFun := inductionLift ρ τ
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
  left_inv A := by
    apply inductionEvaluation_injective ρ τ
    apply Representation.IntertwiningMap.ext
    ext v
    change (A (ρ 1 v)).val 1 = (A v).val 1
    simp
  right_inv A := by
    apply Representation.IntertwiningMap.ext
    ext v
    change A (ρ 1 v) = A v
    simp

end FiniteGeneralLinear
