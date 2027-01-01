module

public import FiniteGeneralLinear.FiniteGroup.Constituents.Subquotients

/-!
# Nonzero subquotients of irreducible representations

A subrepresentation presenting a nonzero subquotient of an irreducible
representation is the whole representation. The resulting nonzero
surjection is also injective. Thus the subquotient is equivalent to the
original representation, in every coefficient characteristic.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- A nonzero subquotient of an irreducible representation is equivalent
to that representation, without a semisimplicity assumption. -/
theorem IsSubquotient.nonempty_equiv_of_irreducible
    {ρ : Representation k G V} {τ : Representation k G W}
    [Nontrivial V] [Representation.IsIrreducible τ] (h : IsSubquotient ρ τ) :
    Nonempty (ρ.Equiv τ) := by
  obtain ⟨S, A, hA⟩ := h
  have hS : S ≠ ⊥ := by
    intro hbot
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨x, hx⟩ := hA v
    have hxzero : x = 0 := by
      apply Subtype.ext
      have hm : x.val ∈ (⊥ : Subrepresentation τ).toSubmodule := by
        simpa only [hbot] using x.property
      exact hm
    exact hv (hx.symm.trans (by rw [hxzero, map_zero]))
  have htop : S = ⊤ := (eq_bot_or_eq_top S).resolve_left hS
  let I := subrepresentationInclusion S
  have hI : Function.Bijective I := by
    refine ⟨Subtype.val_injective, ?_⟩
    intro w
    exact ⟨⟨w, by rw [htop]; trivial⟩, rfl⟩
  let e := I.ofBijective hI
  let T := A.comp e.symm.toIntertwiningMap
  have hT : Function.Surjective T := hA.comp e.symm.surjective
  have hne : T ≠ 0 := by
    intro hz
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨w, hw⟩ := hT v
    exact hv (hw.symm.trans (by rw [hz]; rfl))
  exact ⟨(T.ofBijective
    ⟨(Representation.IsIrreducible.injective_or_eq_zero T).resolve_right hne, hT⟩).symm⟩

end FiniteGeneralLinear
