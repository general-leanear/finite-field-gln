module

public import FiniteGeneralLinear.FiniteGroup.Jacquet.SurjectiveJacquet
public import FiniteGeneralLinear.FiniteGroup.Constituents.Constituents

/-!
# Jacquet restriction of invariant ranges

The range of a Jacquet-restricted intertwiner embeds in the Jacquet module
of its original range. If the intertwiner is idempotent, this is an
equivalence. Jacquet restriction also preserves representation
equivalences. These results require no invertibility assumption on the
kernel order.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k P L V : Type*} [Field k] [Group P] [Group L]
  [AddCommGroup V] [Module k V]

/-- The range of a restricted intertwiner maps to the fixed vectors in the
original range. -/
def surjectiveJacquetRangeEmbeddingLinear (φ : P →* L) (hφ : Function.Surjective φ)
    (ρ : Representation k P V) (A : ρ.IntertwiningMap ρ) :
    (surjectiveJacquetMap φ hφ A).range.toSubmodule →ₗ[k]
      Representation.invariants (A.range.toRepresentation.comp φ.ker.subtype) := by
  let AJ := surjectiveJacquetMap φ hφ A
  refine {
    toFun := fun x => ⟨⟨x.val.val, ?_⟩, ?_⟩
    map_add' := ?_
    map_smul' := ?_ }
  · obtain ⟨y, hy⟩ := x.property
    refine ⟨y.val, ?_⟩
    exact congrArg Subtype.val hy
  · intro n
    apply Subtype.ext
    exact x.val.property n
  · intro x y
    apply Subtype.ext
    apply Subtype.ext
    rfl
  · intro c x
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- The range map is equivariant for the quotient action. -/
def surjectiveJacquetRangeEmbedding (φ : P →* L) (hφ : Function.Surjective φ)
    (ρ : Representation k P V) (A : ρ.IntertwiningMap ρ) :
    let AJ := surjectiveJacquetMap φ hφ A
    AJ.range.toRepresentation.IntertwiningMap
      (surjectiveJacquet φ hφ A.range.toRepresentation) := by
  let E := surjectiveJacquetRangeEmbeddingLinear φ hφ ρ A
  refine ⟨E, ?_⟩
  intro l
  obtain ⟨p, rfl⟩ := hφ l
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  apply Subtype.ext
  simp only [LinearMap.comp_apply]
  change (surjectiveJacquet φ hφ ρ (φ p) x.val : V) =
    ((surjectiveJacquet φ hφ A.range.toRepresentation (φ p) (E x)).val : V)
  have hr := congrArg (fun y : A.range.toSubmodule => (y : V))
    (surjectiveJacquet_action φ hφ A.range.toRepresentation p (E x))
  change ((surjectiveJacquet φ hφ A.range.toRepresentation (φ p) (E x)).val : V) =
    ρ p x.val.val at hr
  rw [hr]
  exact surjectiveJacquet_action φ hφ ρ p x.val

/-- The range map is injective for every intertwiner. -/
theorem surjectiveJacquetRangeEmbedding_injective (φ : P →* L) (hφ : Function.Surjective φ)
    (ρ : Representation k P V) (A : ρ.IntertwiningMap ρ) :
    Function.Injective (surjectiveJacquetRangeEmbedding φ hφ ρ A) := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z => z.val.val) h

/-- An idempotent fixes its range, so its Jacquet range contains every fixed
vector of the original range. -/
theorem surjectiveJacquetRangeEmbedding_surjective (φ : P →* L) (hφ : Function.Surjective φ)
    (ρ : Representation k P V) (A : ρ.IntertwiningMap ρ) (hA : ∀ x, A (A x) = A x) :
    Function.Surjective (surjectiveJacquetRangeEmbedding φ hφ ρ A) := by
  let AJ := surjectiveJacquetMap φ hφ A
  intro y
  let a : Representation.invariants (ρ.comp φ.ker.subtype) := ⟨y.val.val, fun n => by
    have h := congrArg Subtype.val (y.property n)
    exact h⟩
  have ha : A a.val = a.val := by
    obtain ⟨x, hx⟩ := y.val.property
    change A x = y.val.val at hx
    change A y.val.val = y.val.val
    rw [← hx, hA]
  have ha' : AJ a = a := by
    apply Subtype.ext
    exact ha
  let x : AJ.range.toSubmodule := ⟨a, ⟨a, ha'⟩⟩
  refine ⟨x, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  rfl

/-- Jacquet restriction commutes with the range of an idempotent
intertwiner. -/
def surjectiveJacquetRangeEquiv (φ : P →* L) (hφ : Function.Surjective φ)
    (ρ : Representation k P V) (A : ρ.IntertwiningMap ρ) (hA : ∀ x, A (A x) = A x) :
    let AJ := surjectiveJacquetMap φ hφ A
    AJ.range.toRepresentation.Equiv (surjectiveJacquet φ hφ A.range.toRepresentation) := by
  let E := surjectiveJacquetRangeEmbedding φ hφ ρ A
  exact Representation.Equiv.mk
    (LinearEquiv.ofBijective E.toLinearMap
      ⟨surjectiveJacquetRangeEmbedding_injective φ hφ ρ A,
        surjectiveJacquetRangeEmbedding_surjective φ hφ ρ A hA⟩)
    E.isIntertwining'

variable {W : Type*} [AddCommGroup W] [Module k W]

/-- A representation equivalence restricts to a Jacquet equivalence. -/
def surjectiveJacquetEquiv (φ : P →* L) (hφ : Function.Surjective φ)
    {ρ : Representation k P V} {τ : Representation k P W} (e : ρ.Equiv τ) :
    (surjectiveJacquet φ hφ ρ).Equiv (surjectiveJacquet φ hφ τ) := by
  let E := surjectiveJacquetMap φ hφ e.toIntertwiningMap
  let F := surjectiveJacquetMap φ hφ e.symm.toIntertwiningMap
  let e' : Representation.invariants (ρ.comp φ.ker.subtype) ≃ₗ[k]
      Representation.invariants (τ.comp φ.ker.subtype) := {
    toFun := E
    invFun := F
    left_inv := by
      intro x
      apply Subtype.ext
      change e.symm (e x.val) = x.val
      exact e.symm_apply_apply x.val
    right_inv := by
      intro x
      apply Subtype.ext
      change e (e.symm x.val) = x.val
      exact e.apply_symm_apply x.val
    map_add' := fun x y => map_add E x y
    map_smul' := fun c x => map_smul E c x }
  exact Representation.Equiv.mk e' E.isIntertwining'

end FiniteGeneralLinear
