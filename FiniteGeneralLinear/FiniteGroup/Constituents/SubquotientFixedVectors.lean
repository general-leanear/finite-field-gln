module

public import FiniteGeneralLinear.FiniteGroup.Constituents.Subquotients
public import FiniteGeneralLinear.Modular.Jacquet.ModularJacquetAdjunction

/-!
# Fixed vectors in an ambient representation from a subquotient

When a subgroup has invertible order, a nonzero fixed vector in a
subquotient lifts to a nonzero fixed vector in the ambient representation.
Average a preimage inside the subrepresentation presenting the
subquotient. The subgroup need not be normal, and no semisimplicity of the
ambient group is required. This permits complete-flag fixed-vector
criteria to be applied to modular constituents.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- A nonzero subgroup-fixed vector in a subquotient lifts to a nonzero
fixed vector in the ambient representation if the subgroup order is nonzero. -/
theorem IsSubquotient.exists_nonzero_subgroup_fixed
    {ρ : Representation k G W} {τ : Representation k G V} (h : IsSubquotient ρ τ)
    (N : Subgroup G) [Fintype N] (hcard : (Fintype.card N : k) ≠ 0)
    (w : W) (hw : w ≠ 0) (hfix : w ∈ Representation.invariants (ρ.comp N.subtype)) :
    ∃ v : V, v ≠ 0 ∧ v ∈ Representation.invariants (τ.comp N.subtype) := by
  obtain ⟨S, T, hT⟩ := h
  obtain ⟨x, hx⟩ := hT w
  let v := averagingToInvariants S.toRepresentation N x
  have hTv : T v.val = w := by
    change T (averagingProjection (S.toRepresentation.comp N.subtype) x) = w
    have he : T (averagingProjection (S.toRepresentation.comp N.subtype) x) =
        averagingProjection (ρ.comp N.subtype) (T x) := by
      simp only [averagingProjection, LinearMap.smul_apply, sumAction_apply,
        map_smul, map_sum, MonoidHom.comp_apply, Subgroup.subtype_apply, T.isIntertwining]
    rw [he, hx]
    exact congrArg Subtype.val (modularAveragingToInvariants_subtype ρ N hcard ⟨w, hfix⟩)
  refine ⟨v.val.val, ?_, ?_⟩
  · intro hv
    have hz : v.val = 0 := Subtype.ext hv
    apply hw
    rw [← hTv, hz, map_zero]
  · intro n
    exact congrArg Subtype.val (v.property n)

/-- Vanishing of subgroup-fixed vectors descends to subquotients when the
subgroup order is nonzero in the coefficient field. -/
theorem IsSubquotient.invariants_eq_bot_of_ambient
    {ρ : Representation k G W} {τ : Representation k G V} (h : IsSubquotient ρ τ)
    (N : Subgroup G) [Fintype N] (hcard : (Fintype.card N : k) ≠ 0)
    (hτ : Representation.invariants (τ.comp N.subtype) = ⊥) :
    Representation.invariants (ρ.comp N.subtype) = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro w hw
  by_contra hn
  have hwne : w ≠ 0 := by simpa only [Submodule.mem_bot] using hn
  obtain ⟨v, hv, hvfix⟩ := h.exists_nonzero_subgroup_fixed N hcard w hwne hw
  rw [hτ] at hvfix
  exact hv hvfix

end FiniteGeneralLinear
