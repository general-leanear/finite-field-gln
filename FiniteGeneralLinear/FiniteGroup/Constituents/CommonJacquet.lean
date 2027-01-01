module

public import FiniteGeneralLinear.FiniteGroup.Jacquet.JacquetAdjunction

/-!
# Common Jacquet spaces in an intertwining problem

Suppose each element of a normal subgroup is a product of an element acting
trivially on the source and an element acting trivially on the target. Every
intertwiner then factors through the fixed spaces of that subgroup. For a split
quotient this is an explicit linear equivalence of intertwining spaces.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k P L V W : Type*} [Field k] [Group P] [Group L]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Simultaneous pullback by a group isomorphism preserves the intertwining space. -/
def intertwiningGroupEquiv (e : L ≃* P) (ρ : Representation k P V)
    (σ : Representation k P W) :
    ρ.IntertwiningMap σ ≃ₗ[k]
      Representation.IntertwiningMap (ρ.comp e.toMonoidHom) (σ.comp e.toMonoidHom) where
  toFun A := ⟨A.toLinearMap, fun l => A.isIntertwining' (e l)⟩
  invFun B := ⟨B.toLinearMap, fun g => by
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e.apply_symm_apply]
      using B.isIntertwining' (e.symm g)⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- An intertwiner restricts to a map on the common kernel-fixed spaces. -/
def commonJacquetRestrict (φ : P →* L) (s : L →* P)
    (ρ : Representation k P V) (σ : Representation k P W) (A : ρ.IntertwiningMap σ) :
    Representation.IntertwiningMap (splitJacquet φ s ρ) (splitJacquet φ s σ) where
  toLinearMap :=
    { toFun v := ⟨A v, by
        intro u
        change σ u.val (A v.val) = A v.val
        rw [← A.isIntertwining]
        exact congrArg A (v.property u)⟩
      map_add' := by intros; apply Subtype.ext; exact map_add A _ _
      map_smul' := by intros; apply Subtype.ext; exact map_smul A _ _ }
  isIntertwining' l := by
    ext v
    exact congrArg (fun f : V →ₗ[k] W => f v.val) (A.isIntertwining' (s l))

variable [CharZero k]

/-- Extend a map of common Jacquet spaces using averaging on the source. -/
def commonJacquetExtend (φ : P →* L) (s : L →* P) (hs : ∀ l, φ (s l) = l)
    [Fintype φ.ker] (ρ : Representation k P V) (σ : Representation k P W)
    (B : Representation.IntertwiningMap (splitJacquet φ s ρ) (splitJacquet φ s σ)) :
    ρ.IntertwiningMap σ where
  toLinearMap := (Representation.invariants (σ.comp φ.ker.subtype)).subtype.comp
    (B.toLinearMap.comp (averagingToInvariants ρ φ.ker))
  isIntertwining' g := by
    ext v
    change (B (averagingToInvariants ρ φ.ker (ρ g v)) : W) =
      σ g (B (averagingToInvariants ρ φ.ker v))
    have he : averagingToInvariants ρ φ.ker (ρ g v) =
        splitJacquet φ s ρ (φ g) (averagingToInvariants ρ φ.ker v) := by
      apply Subtype.ext
      change averagingProjection (ρ.comp φ.ker.subtype) (ρ g v) = _
      rw [averagingProjection_normal]
      exact splitJacquet_action φ s hs ρ g (averagingToInvariants ρ φ.ker v)
    rw [he, B.isIntertwining]
    exact (splitJacquet_action φ s hs σ g _).symm

omit [CharZero k] in
/-- A product of a source kernel element and a target kernel element is invisible
to every intertwiner.

Reference: Related common Jacquet constituents: Carmon2023, Theorem
3.15 (parabolic Mackey
formula), and §3.17.
-/
theorem intertwiner_apply_of_kernel_product (ρ : Representation k P V)
    (σ : Representation k P W) (A : ρ.IntertwiningMap σ)
    (a b : P) (ha : ρ a = 1) (hb : σ b = 1) (v : V) :
    A (ρ (a * b) v) = A v := by
  rw [map_mul, Module.End.mul_apply, ha]
  change A (ρ b v) = A v
  rw [A.isIntertwining, hb]
  rfl

/-- Reduction of an intertwining space to its common split quotient. -/
def commonJacquetHomEquiv (φ : P →* L) (s : L →* P) (hs : ∀ l, φ (s l) = l)
    [Fintype φ.ker] (ρ : Representation k P V) (σ : Representation k P W)
    (hker : ∀ u : φ.ker, ∃ a b : P, u.val = a * b ∧ ρ a = 1 ∧ σ b = 1) :
    ρ.IntertwiningMap σ ≃ₗ[k]
      Representation.IntertwiningMap (splitJacquet φ s ρ) (splitJacquet φ s σ) where
  toFun := commonJacquetRestrict φ s ρ σ
  invFun := commonJacquetExtend φ s hs ρ σ
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
  left_inv A := by
    apply Representation.IntertwiningMap.ext
    ext v
    change A (averagingProjection (ρ.comp φ.ker.subtype) v) = A v
    have hA (u : φ.ker) : A (ρ u.val v) = A v := by
      obtain ⟨a, b, he, ha, hb⟩ := hker u
      rw [he]
      exact intertwiner_apply_of_kernel_product ρ σ A a b ha hb v
    have hc : (Fintype.card φ.ker : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [averagingProjection, LinearMap.smul_apply, sumAction_apply, map_smul,
      map_sum, MonoidHom.comp_apply, Subgroup.subtype_apply, hA, Finset.sum_const,
      Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hc, one_smul]
  right_inv B := by
    apply Representation.IntertwiningMap.ext
    ext v
    change (B (averagingToInvariants ρ φ.ker v) : W) = B v
    rw [averagingToInvariants_subtype]

end FiniteGeneralLinear
