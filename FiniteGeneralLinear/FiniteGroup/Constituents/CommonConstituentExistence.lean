module

public import FiniteGeneralLinear.FiniteGroup.Constituents.CommonConstituents

/-! # A common constituent from a nonzero intertwining space

## References

- Related common-constituent criterion: Carmon2023, §2.1, Theorem
2.5 and Theorems 2.6–2.7;
  Theorem 3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {K G V W : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Group G] [Finite G]
  [AddCommGroup V] [Module K V] [Module.Finite K V]
  [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : Representation K G V) (σ : Representation K G W)

/-- A nonzero intertwining space gives an irreducible constituent common to both
representations. -/
theorem exists_common_constituent_of_finrank_intertwining_pos
    (h : 0 < Module.finrank K (ρ.IntertwiningMap σ)) :
    ∃ χ : IrreducibleCharacter K G,
      IsSubrepresentation χ.representation ρ ∧ IsSubrepresentation χ.representation σ := by
  classical
  rw [finrank_intertwining_eq_sum_multiplicities] at h
  obtain ⟨χ, _, hχ⟩ := Finset.sum_pos_iff.mp h
  have hm := mul_ne_zero_iff.mp hχ.ne'
  exact ⟨χ, isSubrepresentation_of_finrank_ne_zero hm.1,
    isSubrepresentation_of_finrank_ne_zero hm.2⟩

end FiniteGeneralLinear
