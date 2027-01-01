module

public import FiniteGeneralLinear.FiniteGroup.Constituents.Subquotients
public import FiniteGeneralLinear.FiniteGroup.Induction.InductionExactness

/-!
# Induction preserves subquotients

The subgroup induction used for finite groups preserves both embeddings and
surjections in every characteristic. Therefore an induced subquotient is a
subquotient of the induced ambient representation. This is needed to refine
cuspidal inducing data without assuming semisimplicity.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Induction from a subgroup preserves occurrence as a subquotient. -/
theorem IsSubquotient.induced (H : Subgroup G) {ρ : Representation k H V}
    {σ : Representation k H W} (h : IsSubquotient ρ σ) :
    IsSubquotient (FiniteGeneralLinear.induced H ρ) (FiniteGeneralLinear.induced H σ) := by
  obtain ⟨S, q, hq⟩ := h
  have hs : IsSubrepresentation (FiniteGeneralLinear.induced H S.toRepresentation)
      (FiniteGeneralLinear.induced H σ) :=
    ⟨Representation.coindMap H.subtype (subrepresentationInclusion S),
      inducedMap_injective H (subrepresentationInclusion S) Subtype.val_injective⟩
  have hq' : IsSubquotient (FiniteGeneralLinear.induced H ρ)
      (FiniteGeneralLinear.induced H S.toRepresentation) :=
    IsSubquotient.of_surjective (Representation.coindMap H.subtype q) (inducedMap_surjective H q hq)
  exact hq'.trans hs.isSubquotient

end FiniteGeneralLinear
