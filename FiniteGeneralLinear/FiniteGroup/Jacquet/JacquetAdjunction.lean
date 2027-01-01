module

public import FiniteGeneralLinear.FiniteGroup.Jacquet.JacquetVanishing
public import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Jacquet adjunction for a split quotient

For a finite normal subgroup, averaging is an equivariant projection onto its
fixed vectors. For a split quotient `P → L` this proves the adjunction between
inflation and the Jacquet representation of `L`, with explicit inverse maps.

## References

- Related Jacquet adjunction: Carmon2023, §2.1, Theorem 2.5
(Frobenius reciprocity), and Theorem
  3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped BigOperators

variable {k P L V W : Type*} [Field k] [CharZero k] [Group P] [Group L]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

omit [CharZero k] in
/-- Averaging over a normal subgroup commutes with the ambient group action. -/
theorem averagingProjection_normal (ρ : Representation k P V)
    (N : Subgroup P) [N.Normal] [Fintype N] (g : P) (v : V) :
    averagingProjection (ρ.comp N.subtype) (ρ g v) =
      ρ g (averagingProjection (ρ.comp N.subtype) v) := by
  simp only [averagingProjection, LinearMap.smul_apply, sumAction_apply, map_smul,
    map_sum, MonoidHom.comp_apply, Subgroup.subtype_apply]
  congr 1
  calc
    (∑ h : N, ρ h (ρ g v)) =
        ∑ h : N, ρ (MulAut.conjNormal g h : N) (ρ g v) :=
      ((MulAut.conjNormal g : MulAut N).toEquiv.sum_comp _).symm
    _ = ∑ h : N, ρ g (ρ h v) := by
      apply Finset.sum_congr rfl
      intro h _
      rw [MulAut.conjNormal_apply]
      simp [← Module.End.mul_apply, ← map_mul, mul_assoc]

omit [CharZero k] in
/-- The normalized averaging map, with codomain the fixed space. -/
def averagingToInvariants (ρ : Representation k P V) (N : Subgroup P) [Fintype N] :
    V →ₗ[k] Representation.invariants (ρ.comp N.subtype) :=
  (averagingProjection (ρ.comp N.subtype)).codRestrict _
    (averagingProjection_mem (ρ.comp N.subtype))

/-- Normalized averaging fixes a vector already invariant under the subgroup. -/
@[simp]
theorem averagingToInvariants_subtype (ρ : Representation k P V)
    (N : Subgroup P) [Fintype N] (v : Representation.invariants (ρ.comp N.subtype)) :
    averagingToInvariants ρ N v = v := by
  apply Subtype.ext
  exact averagingProjection_of_invariant _ v.property

/-- The Levi action on the Jacquet space of the kernel of a split quotient. -/
abbrev splitJacquet (φ : P →* L) (s : L →* P) (ρ : Representation k P V) :
    Representation k L (Representation.invariants (ρ.comp φ.ker.subtype)) :=
  (Representation.toInvariants ρ φ.ker).comp s

omit [CharZero k] in
/-- On kernel-fixed vectors an element acts through its Levi component. -/
theorem splitJacquet_action (φ : P →* L) (s : L →* P)
    (hs : ∀ l, φ (s l) = l) (ρ : Representation k P V) (g : P)
    (v : Representation.invariants (ρ.comp φ.ker.subtype)) :
    ρ g v = (splitJacquet φ s ρ (φ g) v : V) := by
  let u : φ.ker := ⟨(s (φ g))⁻¹ * g, by simp [MonoidHom.mem_ker, hs]⟩
  have hu := v.property u
  change ρ u.val v.val = v.val at hu
  have he : g = s (φ g) * u.val := by dsimp [u]; group
  change ρ g v.val = ρ (s (φ g)) v.val
  nth_rw 1 [he]
  rw [map_mul, Module.End.mul_apply, hu]

/-- Restriction of an intertwiner to the Jacquet space. -/
def splitJacquetRestrict (φ : P →* L) (s : L →* P) (hs : ∀ l, φ (s l) = l)
    (ρ : Representation k P V) (σ : Representation k L W)
    (A : Representation.IntertwiningMap ρ (σ.comp φ)) :
    Representation.IntertwiningMap (splitJacquet φ s ρ) σ where
  toLinearMap := A.toLinearMap.comp (Representation.invariants (ρ.comp φ.ker.subtype)).subtype
  isIntertwining' l := by
    ext v
    change A (ρ (s l) v.val) = σ l (A v.val)
    rw [A.isIntertwining]
    change σ (φ (s l)) (A v.val) = _
    rw [hs]

omit [CharZero k] in
/-- Extension from the Jacquet space by normalized averaging. -/
def splitJacquetExtend (φ : P →* L) (s : L →* P) (hs : ∀ l, φ (s l) = l)
    [Fintype φ.ker] (ρ : Representation k P V) (σ : Representation k L W)
    (B : Representation.IntertwiningMap (splitJacquet φ s ρ) σ) :
    Representation.IntertwiningMap ρ (σ.comp φ) where
  toLinearMap := B.toLinearMap.comp (averagingToInvariants ρ φ.ker)
  isIntertwining' g := by
    ext v
    change B (averagingToInvariants ρ φ.ker (ρ g v)) =
      σ (φ g) (B (averagingToInvariants ρ φ.ker v))
    have he : averagingToInvariants ρ φ.ker (ρ g v) =
        splitJacquet φ s ρ (φ g) (averagingToInvariants ρ φ.ker v) := by
      apply Subtype.ext
      change averagingProjection (ρ.comp φ.ker.subtype) (ρ g v) = _
      rw [averagingProjection_normal]
      exact splitJacquet_action φ s hs ρ g (averagingToInvariants ρ φ.ker v)
    rw [he, B.isIntertwining]

/-- Frobenius adjunction between Jacquet restriction and inflation. -/
def splitJacquetAdjunction (φ : P →* L) (s : L →* P) (hs : ∀ l, φ (s l) = l)
    [Fintype φ.ker] (ρ : Representation k P V) (σ : Representation k L W) :
    Representation.IntertwiningMap ρ (σ.comp φ) ≃ₗ[k]
      Representation.IntertwiningMap (splitJacquet φ s ρ) σ where
  toFun := splitJacquetRestrict φ s hs ρ σ
  invFun := splitJacquetExtend φ s hs ρ σ
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
  left_inv A := by
    apply Representation.IntertwiningMap.ext
    ext v
    change A (averagingProjection (ρ.comp φ.ker.subtype) v) = A v
    have hc : (Fintype.card φ.ker : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hA (u : φ.ker) : A (ρ u.val v) = A v := by
      rw [A.isIntertwining]
      change σ (φ u.val) (A v) = A v
      rw [u.property, σ.map_one]
      rfl
    simp only [averagingProjection, LinearMap.smul_apply, sumAction_apply, map_smul,
      map_sum, MonoidHom.comp_apply, Subgroup.subtype_apply, hA, Finset.sum_const,
      Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hc, one_smul]
  right_inv B := by
    apply Representation.IntertwiningMap.ext
    ext v
    change B (averagingToInvariants ρ φ.ker v) = B v
    rw [averagingToInvariants_subtype]

end FiniteGeneralLinear
