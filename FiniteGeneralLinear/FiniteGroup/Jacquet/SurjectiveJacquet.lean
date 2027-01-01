module

public import FiniteGeneralLinear.Modular.Jacquet.ModularJacquetAdjunction

/-!
# Jacquet restriction through a surjective quotient

The kernel-fixed space of a representation of `P` carries a canonical
representation of any quotient `L` presented by a surjective homomorphism.
Inflation is left adjoint to this Jacquet restriction. If the kernel is finite
and its order is nonzero in the coefficient field, averaging also gives the
opposite adjunction and exactness. No group-homomorphic section is needed.
-/

@[expose] public section

noncomputable section
namespace FiniteGeneralLinear

variable {k P L V W : Type*} [Field k] [Group P] [Group L]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The action of a surjective quotient on the kernel-fixed vectors. -/
abbrev surjectiveJacquet (φ : P →* L) (hφ : Function.Surjective φ)
    (ρ : Representation k P V) :
    Representation k L (Representation.invariants (ρ.comp φ.ker.subtype)) :=
  (Representation.quotientToInvariants ρ φ.ker).comp
    (QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm.toMonoidHom

/-- A lift acts on fixed vectors through its quotient element. -/
@[simp]
theorem surjectiveJacquet_action (φ : P →* L) (hφ : Function.Surjective φ)
    (ρ : Representation k P V) (g : P)
    (v : Representation.invariants (ρ.comp φ.ker.subtype)) :
    (surjectiveJacquet φ hφ ρ (φ g) v : V) = ρ g v := by
  let e := QuotientGroup.quotientKerEquivOfSurjective φ hφ
  have he : e.symm (φ g) = (g : P ⧸ φ.ker) := by
    apply e.injective
    rw [e.apply_symm_apply]
    rfl
  change (Representation.quotientToInvariants ρ φ.ker (e.symm (φ g)) v : V) = ρ g v
  rw [he]
  rfl

/-- Inflation is left adjoint to kernel-fixed vectors. -/
def inflationSurjectiveJacquetAdjunction (φ : P →* L) (hφ : Function.Surjective φ)
    (ρ : Representation k P V) (σ : Representation k L W) :
    Representation.IntertwiningMap (σ.comp φ) ρ ≃ₗ[k]
      Representation.IntertwiningMap σ (surjectiveJacquet φ hφ ρ) where
  toFun A := {
    toLinearMap := A.toLinearMap.codRestrict _ (fun v u => by
      change ρ u.val (A v) = A v
      rw [← A.isIntertwining]
      change A (σ (φ u.val) v) = A v
      rw [u.property, σ.map_one]
      rfl)
    isIntertwining' l := by
      obtain ⟨g, rfl⟩ := hφ l
      ext v
      change A (σ (φ g) v) = (surjectiveJacquet φ hφ ρ (φ g) ⟨A v, _⟩ : V)
      rw [surjectiveJacquet_action, ← A.isIntertwining]
      rfl }
  invFun B := {
    toLinearMap := (Representation.invariants (ρ.comp φ.ker.subtype)).subtype.comp B.toLinearMap
    isIntertwining' g := by
      ext v
      change (B (σ (φ g) v)).val = ρ g (B v).val
      rw [B.isIntertwining, surjectiveJacquet_action] }
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restrict an intertwiner into an inflated representation to fixed vectors. -/
def surjectiveJacquetRestrict (φ : P →* L) (hφ : Function.Surjective φ)
    (ρ : Representation k P V) (σ : Representation k L W)
    (A : Representation.IntertwiningMap ρ (σ.comp φ)) :
    Representation.IntertwiningMap (surjectiveJacquet φ hφ ρ) σ where
  toLinearMap := A.toLinearMap.comp (Representation.invariants (ρ.comp φ.ker.subtype)).subtype
  isIntertwining' l := by
    obtain ⟨g, rfl⟩ := hφ l
    ext v
    change A (surjectiveJacquet φ hφ ρ (φ g) v).val = σ (φ g) (A v.val)
    rw [surjectiveJacquet_action, A.isIntertwining]
    rfl

/-- Extend an intertwiner from fixed vectors by averaging over the kernel. -/
def surjectiveJacquetExtend (φ : P →* L) (hφ : Function.Surjective φ)
    [Fintype φ.ker] (ρ : Representation k P V) (σ : Representation k L W)
    (B : Representation.IntertwiningMap (surjectiveJacquet φ hφ ρ) σ) :
    Representation.IntertwiningMap ρ (σ.comp φ) where
  toLinearMap := B.toLinearMap.comp (averagingToInvariants ρ φ.ker)
  isIntertwining' g := by
    ext v
    change B (averagingToInvariants ρ φ.ker (ρ g v)) =
      σ (φ g) (B (averagingToInvariants ρ φ.ker v))
    have he : averagingToInvariants ρ φ.ker (ρ g v) =
        surjectiveJacquet φ hφ ρ (φ g) (averagingToInvariants ρ φ.ker v) := by
      apply Subtype.ext
      change averagingProjection (ρ.comp φ.ker.subtype) (ρ g v) = _
      rw [averagingProjection_normal]
      exact (surjectiveJacquet_action φ hφ ρ g (averagingToInvariants ρ φ.ker v)).symm
    rw [he, B.isIntertwining]

/-- Averaging gives the adjunction from a representation to an inflation. -/
def surjectiveJacquetAdjunction (φ : P →* L) (hφ : Function.Surjective φ)
    [Fintype φ.ker] (hcard : (Fintype.card φ.ker : k) ≠ 0)
    (ρ : Representation k P V) (σ : Representation k L W) :
    Representation.IntertwiningMap ρ (σ.comp φ) ≃ₗ[k]
      Representation.IntertwiningMap (surjectiveJacquet φ hφ ρ) σ where
  toFun := surjectiveJacquetRestrict φ hφ ρ σ
  invFun := surjectiveJacquetExtend φ hφ ρ σ
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
  left_inv A := by
    apply Representation.IntertwiningMap.ext
    ext v
    change A (averagingProjection (ρ.comp φ.ker.subtype) v) = A v
    have hA (u : φ.ker) : A (ρ u.val v) = A v := by
      rw [A.isIntertwining]
      change σ (φ u.val) (A v) = A v
      rw [u.property, σ.map_one]
      rfl
    simp only [averagingProjection, LinearMap.smul_apply, sumAction_apply, map_smul,
      map_sum, MonoidHom.comp_apply, Subgroup.subtype_apply, hA, Finset.sum_const,
      Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  right_inv B := by
    apply Representation.IntertwiningMap.ext
    ext v
    change B (averagingToInvariants ρ φ.ker v) = B v
    rw [modularAveragingToInvariants_subtype ρ φ.ker hcard]

/-- An intertwiner restricts to a map of the quotient Jacquet representations. -/
def surjectiveJacquetMap (φ : P →* L) (hφ : Function.Surjective φ)
    {ρ : Representation k P V} {τ : Representation k P W} (A : ρ.IntertwiningMap τ) :
    (surjectiveJacquet φ hφ ρ).IntertwiningMap (surjectiveJacquet φ hφ τ) where
  toLinearMap := A.toLinearMap.restrict (fun v hv u => by
    change τ u.val (A v) = A v
    rw [← A.isIntertwining]
    exact congrArg A (hv u))
  isIntertwining' l := by
    obtain ⟨g, rfl⟩ := hφ l
    ext v
    change A (surjectiveJacquet φ hφ ρ (φ g) v).val =
      (surjectiveJacquet φ hφ τ (φ g) ⟨A v.val, _⟩ : W)
    rw [surjectiveJacquet_action, surjectiveJacquet_action, A.isIntertwining]

/-- Jacquet restriction preserves injective intertwiners. -/
theorem surjectiveJacquetMap_injective (φ : P →* L) (hφ : Function.Surjective φ)
    {ρ : Representation k P V} {τ : Representation k P W}
    (A : ρ.IntertwiningMap τ) (hA : Function.Injective A) :
    Function.Injective (surjectiveJacquetMap φ hφ A) := by
  intro v w h
  exact Subtype.ext (hA (congrArg Subtype.val h))

/-- Kernel averaging lifts fixed vectors through a surjective intertwiner. -/
theorem surjectiveJacquetMap_surjective (φ : P →* L) (hφ : Function.Surjective φ)
    [Fintype φ.ker] (hcard : (Fintype.card φ.ker : k) ≠ 0)
    {ρ : Representation k P V} {τ : Representation k P W}
    (A : ρ.IntertwiningMap τ) (hA : Function.Surjective A) :
    Function.Surjective (surjectiveJacquetMap φ hφ A) := by
  intro w
  obtain ⟨v, hv⟩ := hA w.val
  refine ⟨averagingToInvariants ρ φ.ker v, Subtype.ext ?_⟩
  change A (averagingProjection (ρ.comp φ.ker.subtype) v) = w.val
  have he : A (averagingProjection (ρ.comp φ.ker.subtype) v) =
      averagingProjection (τ.comp φ.ker.subtype) (A v) := by
    simp only [averagingProjection, LinearMap.smul_apply, sumAction_apply,
      map_smul, map_sum, MonoidHom.comp_apply, Subgroup.subtype_apply, A.isIntertwining]
  rw [he, hv]
  exact congrArg Subtype.val (modularAveragingToInvariants_subtype τ φ.ker hcard w)

/-- Jacquet restriction preserves exact pairs when the kernel order is nonzero. -/
theorem surjectiveJacquetMap_exact (φ : P →* L) (hφ : Function.Surjective φ)
    [Fintype φ.ker] (hcard : (Fintype.card φ.ker : k) ≠ 0)
    {U : Type*} [AddCommGroup U] [Module k U]
    {ρ : Representation k P V} {τ : Representation k P W} {σ : Representation k P U}
    (A : ρ.IntertwiningMap τ) (B : τ.IntertwiningMap σ)
    (h : LinearMap.range A.toLinearMap = LinearMap.ker B.toLinearMap) :
    LinearMap.range (surjectiveJacquetMap φ hφ A).toLinearMap =
      LinearMap.ker (surjectiveJacquetMap φ hφ B).toLinearMap := by
  apply le_antisymm
  · rintro w ⟨v, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change B (A v.val) = 0
    have hv : A v.val ∈ LinearMap.range A.toLinearMap := ⟨_, rfl⟩
    rw [h] at hv
    exact hv
  · intro w hw
    have hb : B w.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hw)
    obtain ⟨v, hv⟩ := h.symm ▸ (show w.val ∈ LinearMap.ker B.toLinearMap from hb)
    refine ⟨averagingToInvariants ρ φ.ker v, Subtype.ext ?_⟩
    change A (averagingProjection (ρ.comp φ.ker.subtype) v) = w.val
    have he : A (averagingProjection (ρ.comp φ.ker.subtype) v) =
        averagingProjection (τ.comp φ.ker.subtype) (A v) := by
      simp only [averagingProjection, LinearMap.smul_apply, sumAction_apply,
        map_smul, map_sum, MonoidHom.comp_apply, Subgroup.subtype_apply, A.isIntertwining]
    change A v = w.val at hv
    rw [he, hv]
    exact congrArg Subtype.val (modularAveragingToInvariants_subtype τ φ.ker hcard w)

/-- For a split quotient the canonical quotient action agrees with the
existing split Jacquet representation. -/
def surjectiveJacquetSplitEquiv (φ : P →* L) (hφ : Function.Surjective φ)
    (s : L →* P) (hs : ∀ l, φ (s l) = l) (ρ : Representation k P V) :
    (surjectiveJacquet φ hφ ρ).Equiv (splitJacquet φ s ρ) :=
  Representation.Equiv.mk (LinearEquiv.refl k _) (by
    intro l
    obtain ⟨g, rfl⟩ := hφ l
    ext v
    change (surjectiveJacquet φ hφ ρ (φ g) v : V) = (splitJacquet φ s ρ (φ g) v : V)
    rw [surjectiveJacquet_action]
    exact splitJacquet_action φ s hs ρ g v)

end FiniteGeneralLinear
