module

public import FiniteGeneralLinear.FiniteGroup.Induction.InductionRelabeling

/-!
# Induction in stages for nested subgroups

Express transitivity of coinduction using a subgroup inclusion `H ≤ P`.
The induced representation of `H` is transported to the corresponding
subgroup of `P`, so both sides use their natural subgroup types. The result
requires no finiteness or semisimplicity assumptions.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]

/-- Induction through an intermediate subgroup agrees with direct induction. -/
def subgroupInductionStages (H P : Subgroup G) (h : H ≤ P) (τ : Representation k H V) :
    (induced P (induced (H.subgroupOf P)
      (τ.comp (Subgroup.subgroupOfEquivOfLe h).toMonoidHom))).Equiv (induced H τ) := by
  let e := Subgroup.subgroupOfEquivOfLe h
  let e₁ := coindTransitivity (H.subgroupOf P).subtype P.subtype (τ.comp e.toMonoidHom)
  have hf : P.subtype.comp (H.subgroupOf P).subtype = H.subtype.comp e.toMonoidHom := by
    ext x
    rfl
  rw [hf] at e₁
  exact e₁.trans (coindDomainEquiv e H.subtype τ).symm

end FiniteGeneralLinear
