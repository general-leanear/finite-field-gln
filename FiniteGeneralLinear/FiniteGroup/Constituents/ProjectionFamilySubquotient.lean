module

public import FiniteGeneralLinear.FiniteGroup.TensorProducts.ProductFamilySubquotient

/-!
# Subquotients of a representation split by projections

A finite family of orthogonal idempotent intertwiners summing to the identity
identifies a representation with the product of their ranges. Consequently,
an irreducible subquotient occurs in one of those ranges, in arbitrary
coefficient characteristic.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V R I : Type*} [Field k] [Group G] [Fintype I]
  [AddCommGroup V] [Module k V] [AddCommGroup R] [Module k R]
  (ρ : Representation k G V) (P : I → ρ.IntertwiningMap ρ)

/-- Orthogonal idempotent intertwiners summing to the identity identify a
representation with the product of their invariant ranges. -/
def completeProjectionsEquiv
    (hidem : ∀ i x, P i (P i x) = P i x)
    (hortho : ∀ i j, i ≠ j → ∀ x, P i (P j x) = 0)
    (hsum : ∀ x, ∑ i, P i x = x) :
    ρ.Equiv (productFamilyRepresentation (fun i => (P i).range.toRepresentation)) := by
  classical
  let e : V ≃ₗ[k] (∀ i, (P i).range.toSubmodule) := {
    toFun := fun x i => ⟨P i x, ⟨x, rfl⟩⟩
    invFun := fun f => ∑ i, (f i).val
    left_inv := hsum
    right_inv := by
      intro f
      funext i
      apply Subtype.ext
      change P i (∑ j, (f j).val) = (f i).val
      rw [map_sum]
      rw [Finset.sum_eq_single i]
      · obtain ⟨x, hx⟩ := (f i).property
        rw [← hx]
        exact hidem i x
      · intro j hj hji
        obtain ⟨x, hx⟩ := (f j).property
        rw [← hx]
        exact hortho i j hji.symm x
      · intro hi
        exact (hi (Finset.mem_univ _)).elim
    map_add' := by
      intro x y
      funext i
      apply Subtype.ext
      exact map_add (P i) x y
    map_smul' := by
      intro a x
      funext i
      apply Subtype.ext
      exact map_smul (P i) a x }
  refine Representation.Equiv.mk e ?_
  intro g
  apply LinearMap.ext
  intro x
  funext i
  apply Subtype.ext
  exact congrArg (fun f : V →ₗ[k] V => f x) ((P i).isIntertwining' g)

variable (π : Representation k G R) [Representation.IsIrreducible π]

/-- An irreducible subquotient of a representation with complete
orthogonal projections is a subquotient of one projection's range. -/
theorem irreducible_subquotient_of_complete_projections
    (hidem : ∀ i x, P i (P i x) = P i x)
    (hortho : ∀ i j, i ≠ j → ∀ x, P i (P j x) = 0)
    (hsum : ∀ x, ∑ i, P i x = x)
    (hπ : IsSubquotient π ρ) : ∃ i, IsSubquotient π (P i).range.toRepresentation := by
  let e := completeProjectionsEquiv ρ P hidem hortho hsum
  have h := hπ.trans (IsSubrepresentation.of_equiv e).isSubquotient
  exact irreducible_subquotient_productFamily π _ h

end FiniteGeneralLinear
