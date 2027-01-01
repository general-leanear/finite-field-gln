module

public import FiniteGeneralLinear.FiniteGroup.Jacquet.JacquetAdjunction
public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterSpaces

/-! # Inflation and fixed vectors for a split quotient

## References

- Related splitting for Jacquet spaces: Carmon2023, Theorem 3.15,
and §3.17.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k P L V W : Type*} [Field k] [Group P] [Group L]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (p : P →* L) (s : L →* P) (hs : ∀ l, p (s l) = l)

/-- Fixed vectors undo inflation along a split quotient. -/
def splitJacquetInflationEquiv (σ : Representation k L W) :
    Representation.Equiv (splitJacquet p s (σ.comp p)) σ where
  toFun v := v.val
  invFun v := ⟨v, fun u => by
    change σ (p u.val) v = v
    rw [u.property, σ.map_one]
    rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  isIntertwining' l := by
    ext v
    change σ (p (s l)) v.val = σ l v.val
    rw [hs]

/-- Inflation is also left adjoint to fixed vectors. No finiteness is needed. -/
def inflationJacquetAdjunction (ρ : Representation k P V) (σ : Representation k L W) :
    Representation.IntertwiningMap (σ.comp p) ρ ≃ₗ[k]
      Representation.IntertwiningMap σ (splitJacquet p s ρ) where
  toFun A := {
    toLinearMap := A.toLinearMap.codRestrict _ (fun v u => by
      change ρ u.val (A v) = A v
      rw [← A.isIntertwining]
      change A (σ (p u.val) v) = A v
      rw [u.property, σ.map_one]
      rfl)
    isIntertwining' l := by
      ext v
      change A (σ l v) = ρ (s l) (A v)
      rw [← A.isIntertwining]
      change A (σ l v) = A (σ (p (s l)) v)
      rw [hs] }
  invFun B := {
    toLinearMap := (Representation.invariants (ρ.comp p.ker.subtype)).subtype.comp B.toLinearMap
    isIntertwining' g := by
      ext v
      change (B (σ (p g) v)).val = ρ g (B v).val
      rw [B.isIntertwining]
      exact (splitJacquet_action p s hs ρ g (B v)).symm }
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restriction of an intertwiner to kernel-fixed vectors. -/
def splitJacquetMap {ρ : Representation k P V} {τ : Representation k P W}
    (A : ρ.IntertwiningMap τ) :
    Representation.IntertwiningMap (splitJacquet p s ρ) (splitJacquet p s τ) where
  toLinearMap := A.toLinearMap.restrict (fun v hv u => by
    change τ u.val (A v) = A v
    rw [← A.isIntertwining]
    exact congrArg A (hv u))
  isIntertwining' l := by
    ext v
    change A (ρ (s l) v.val) = τ (s l) (A v.val)
    rw [A.isIntertwining]

/-- The map induced on split Jacquet spaces by an injective intertwiner is injective. -/
theorem splitJacquetMap_injective {ρ : Representation k P V} {τ : Representation k P W}
    (A : ρ.IntertwiningMap τ) (hA : Function.Injective A) :
    Function.Injective (splitJacquetMap p s A) := by
  intro v w h
  exact Subtype.ext (hA (congrArg Subtype.val h))

/-- Fixed vectors lift through equivariant surjections in characteristic zero. -/
theorem splitJacquetMap_surjective [Finite p.ker] [CharZero k]
    {ρ : Representation k P V} {τ : Representation k P W}
    (A : ρ.IntertwiningMap τ) (hA : Function.Surjective A) :
    Function.Surjective (splitJacquetMap p s A) := by
  let := Fintype.ofFinite p.ker
  intro w
  obtain ⟨v, hv⟩ := hA w.val
  refine ⟨averagingToInvariants ρ p.ker v, Subtype.ext ?_⟩
  change A (averagingProjection (ρ.comp p.ker.subtype) v) = w.val
  have he : A (averagingProjection (ρ.comp p.ker.subtype) v) =
      averagingProjection (τ.comp p.ker.subtype) (A v) := by
    simp only [averagingProjection, LinearMap.smul_apply, sumAction_apply,
      map_smul, map_sum, MonoidHom.comp_apply, Subgroup.subtype_apply, A.isIntertwining]
  rw [he, hv]
  exact averagingProjection_of_invariant _ w.property

/-- Fixed vectors preserve exactness. -/
theorem splitJacquetMap_exact [Finite p.ker] [CharZero k]
    {U : Type*} [AddCommGroup U] [Module k U]
    {ρ : Representation k P V} {τ : Representation k P W} {σ : Representation k P U}
    (A : ρ.IntertwiningMap τ) (B : τ.IntertwiningMap σ)
    (h : LinearMap.range A.toLinearMap = LinearMap.ker B.toLinearMap) :
    LinearMap.range (splitJacquetMap p s A).toLinearMap =
      LinearMap.ker (splitJacquetMap p s B).toLinearMap := by
  let := Fintype.ofFinite p.ker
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
    refine ⟨averagingToInvariants ρ p.ker v, Subtype.ext ?_⟩
    change A (averagingProjection (ρ.comp p.ker.subtype) v) = w.val
    have he : A (averagingProjection (ρ.comp p.ker.subtype) v) =
        averagingProjection (τ.comp p.ker.subtype) (A v) := by
      simp only [averagingProjection, LinearMap.smul_apply, sumAction_apply,
        map_smul, map_sum, MonoidHom.comp_apply, Subgroup.subtype_apply, A.isIntertwining]
    change A v = w.val at hv
    rw [he, hv]
    exact averagingProjection_of_invariant _ w.property

end FiniteGeneralLinear
