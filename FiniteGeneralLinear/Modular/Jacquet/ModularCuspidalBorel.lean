module

public import FiniteGeneralLinear.Modular.Jacquet.ModularCuspidalDataIntersections
public import FiniteGeneralLinear.Modular.Determinant.ModularDeterminantCuspidalData
public import FiniteGeneralLinear.FiniteGroup.Constituents.SubquotientFixedVectors

/-!
# Complete-flag fixed vectors force rank-one cuspidal blocks

A nonzero complete-flag unipotent fixed vector in a cuspidal induction
evaluates to a nonzero vector at a parabolic-unipotent Mackey intersection.
The proved split-row criterion forces every row of its Bruhat table into
one column. Each complete-flag column has size one, so every original
cuspidal block has size one as well.

In nondefining characteristic the same conclusion holds when a determinant
character occurs merely as a subquotient of the induction: subgroup
averaging lifts its nonzero fixed vector to the ambient induction. This
strengthens the degree restriction for determinant embedding data without
using semisimplicity or assuming uniqueness of modular cuspidal support.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.ModularCuspidalData

variable {F k : Type*} [Field F] [Field k] {n : ℕ} (D : ModularCuspidalData F k n)

/-- A nonzero complete-flag unipotent fixed vector in a cuspidal induction
forces all of its positive inducing blocks to have size one. -/
theorem size_eq_one_of_completeFlag_fixed
    (f : Representation.invariants (D.induced.comp (unipotentRadical (Composition.ones n)).subtype))
    (hf : f ≠ 0) : ∀ i, D.blocks.size i = 1 := by
  obtain ⟨g, v, hv, hfix⟩ := exists_nonzero_coind_intersection_fixed
    D.blocks.parabolic.subtype (unipotentRadical (Composition.ones n))
    ((externalTensorFamily D.factor).comp D.blocks.projection) f hf
  obtain ⟨M, _, hrows⟩ := D.exists_unsplit_bruhat_table_of_fixed (Composition.ones n) g v hv hfix
  have hdegree (i : Fin D.composition.length) : D.composition.blocksFun i = 1 := by
    obtain ⟨j, hj, huniq⟩ := hrows i
    have hrow : D.composition.blocksFun i = M i j := by
      rw [← M.row_sum i]
      apply Finset.sum_eq_single j
      · intro b _ hbj
        exact Nat.eq_zero_of_not_pos (fun hb => hbj (huniq b hb))
      · simp
    have hcol : (Composition.ones n).blocksFun j = 1 := by
      change (List.replicate n 1).get j = 1
      exact List.getElem_replicate j.isLt
    have hle := M.entry_le_col i j
    omega
  intro j
  obtain ⟨i, rfl⟩ := D.blocks.normalization.covers j (D.positive j)
  exact (D.blocks.normalization.size_eq i).symm.trans (hdegree i)

/-- A determinant character occurring as a subquotient of a cuspidal
induction forces every inducing block to have degree one. Only the
unipotent subgroup order must be invertible in the coefficient field. -/
theorem size_eq_one_of_determinant_subquotient [Finite F]
    (hq : (Nat.card F : k) ≠ 0) (α : Fˣ →* kˣ)
    (hD : D.Supports (characterRepresentation (determinantCharacter α n))) :
    ∀ i, D.blocks.size i = 1 := by
  let : AddCommGroup D.Space := Module.addCommMonoidToAddCommGroup k
  let N := unipotentRadical (F := F) (Composition.ones n)
  let : Fintype N := Fintype.ofFinite _
  have hc : (Nat.card N : k) ≠ 0 := by
    rw [← Nat.card_congr (unipotentKernelEquiv (F := F) (Composition.ones n)).toEquiv]
    exact (BlockDecomposition.ofComposition (Composition.ones n)).unipotent_card_ne_zero hq
  have hcard : (Fintype.card N : k) ≠ 0 := by
    simpa only [Nat.card_eq_fintype_card] using hc
  have hfix : (1 : k) ∈ Representation.invariants
      ((characterRepresentation (determinantCharacter α n)).comp N.subtype) := by
    intro u
    simp [determinantCharacter, determinant_unipotent (Composition.ones n) u]
  obtain ⟨v, hv, hvfix⟩ := IsSubquotient.exists_nonzero_subgroup_fixed hD N hcard
    (1 : k) one_ne_zero hfix
  apply D.size_eq_one_of_completeFlag_fixed ⟨v, hvfix⟩
  intro h
  exact hv (congrArg Subtype.val h)

end FiniteGeneralLinear.ModularCuspidalData
