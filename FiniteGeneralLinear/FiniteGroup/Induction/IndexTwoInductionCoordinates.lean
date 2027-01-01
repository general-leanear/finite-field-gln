module

public import FiniteGeneralLinear.FiniteGroup.Induction.InducedEvaluation
public import FiniteGeneralLinear.FiniteGroup.Induction.InductionNontrivial
public import Mathlib.GroupTheory.IndexNormal

/-!
# The two evaluations of induction from an index-two subgroup

An induced function is determined by its values at the identity and at
one element outside the subgroup. Evaluation on that second coset
intertwines the restricted action with conjugation of the inducing
representation. The two delta sections reconstruct every function
without dividing by a group order.

## References

- Girsch--Zelingher, §3.8, the index-two induction case in the
  special-orthogonal gamma construction.
- Willems, Satz 2.3, in the index-two case cited there.
- Carmon2023, §2.1, the induced-function model and Frobenius reciprocity.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  (H : Subgroup G) (ρ : Representation k H V) (hindex : H.index = 2)
  (β : G) (hβ : β ∉ H)

include hindex hβ in
/-- Multiplication by the inverse of the other coset representative returns to the subgroup. -/
theorem indexTwo_mul_inv_mem {g : G} (hg : g ∉ H) : g * β⁻¹ ∈ H := by
  rw [H.mul_mem_iff_of_index_two hindex, H.inv_mem_iff]
  exact iff_of_false hg hβ

include hindex hβ in
/-- Two evaluations determine an induced function from an index-two subgroup. -/
theorem indexTwoInduced_ext {f f' : InducedSpace H ρ}
    (h₁ : f.val 1 = f'.val 1) (h₂ : f.val β = f'.val β) : f = f' := by
  apply Subtype.ext
  funext g
  by_cases hg : g ∈ H
  · have hf := f.property ⟨g, hg⟩ 1
    have hf' := f'.property ⟨g, hg⟩ 1
    rw [h₁] at hf
    simpa only [Subgroup.subtype_apply, mul_one] using hf.trans hf'.symm
  · let a : H := ⟨g * β⁻¹, indexTwo_mul_inv_mem H hindex β hβ hg⟩
    have hf := f.property a β
    have hf' := f'.property a β
    rw [h₂] at hf
    simpa only [Subgroup.subtype_apply, a, inv_mul_cancel_right] using hf.trans hf'.symm

include hindex hβ in
/-- The two translated delta sections reconstruct every induced function. -/
theorem indexTwoInduced_reconstruction (f : InducedSpace H ρ) :
    f = inductionDelta ρ (f.val 1) + induced H ρ β⁻¹ (inductionDelta ρ (f.val β)) := by
  have hβinv : β⁻¹ ∉ H := by simpa only [H.inv_mem_iff] using hβ
  apply indexTwoInduced_ext H ρ hindex β hβ
  · change f.val 1 = (inductionDelta ρ (f.val 1)).val 1 +
      (inductionDelta ρ (f.val β)).val (1 * β⁻¹)
    rw [one_mul, inductionDelta_apply_not_mem ρ _ _ hβinv]
    simpa using (inductionDelta_apply_mem ρ (f.val 1) (1 : H)).symm
  · change f.val β = (inductionDelta ρ (f.val 1)).val β +
      (inductionDelta ρ (f.val β)).val (β * β⁻¹)
    rw [mul_inv_cancel, inductionDelta_apply_not_mem ρ _ _ hβ]
    simpa using (inductionDelta_apply_mem ρ (f.val β) (1 : H)).symm

variable [H.Normal]

/-- Evaluate a subrepresentation of induction on the other coset; the target
is the actual conjugate of the original inducing representation. -/
def inducedSubspaceConjugateEvaluation (S : Subrepresentation (induced H ρ)) :
    Representation.IntertwiningMap (S.toRepresentation.comp H.subtype)
      (ρ.comp (MulAut.conjNormal β).toMonoidHom) where
  toLinearMap :=
    { toFun := fun f => f.val.val β
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  isIntertwining' h := by
    apply LinearMap.ext
    intro f
    change f.val.val (β * h.val) = ρ (MulAut.conjNormal β h) (f.val.val β)
    simpa only [Subgroup.subtype_apply, MulAut.conjNormal_apply,
      mul_assoc, inv_mul_cancel, mul_one] using
      f.val.property (MulAut.conjNormal β h) β

end FiniteGeneralLinear
