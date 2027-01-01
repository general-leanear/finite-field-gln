module

public import FiniteGeneralLinear.FiniteGroup.Constituents.TwoConstituents

/-! # A unique common constituent

Intertwining dimension one means that the two representations have exactly
one common irreducible constituent, occurring once in each. Combining this
with endomorphism dimension two gives the common and new constituents in
the induction in Carmon's Section 5.1.

## References

- Related common constituents in Mackey decomposition: Carmon2023,
§2.1, Theorems 2.6–2.7; Theorem
  3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V W : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [Finite G]
  [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Module.Finite k W]
  (ρ : Representation k G V) (σ : Representation k G W)

theorem finrank_intertwining_pos_of_common_constituent
    (χ : IrreducibleCharacter k G)
    (hρ : multiplicity χ ρ ≠ 0) (hσ : multiplicity χ σ ≠ 0) :
    0 < Module.finrank k (ρ.IntertwiningMap σ) := by
  classical
  have hle := Finset.single_le_sum (s := Finset.univ) (a := χ)
    (f := fun η : IrreducibleCharacter k G => multiplicity η ρ * multiplicity η σ)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ χ)
  rw [← finrank_intertwining_eq_sum_multiplicities] at hle
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero (mul_ne_zero hρ hσ)) hle

theorem common_multiplicities_of_finrank_intertwining_eq_one
    (hd : Module.finrank k (ρ.IntertwiningMap σ) = 1)
    (χ : IrreducibleCharacter k G)
    (hρ : multiplicity χ ρ ≠ 0) (hσ : multiplicity χ σ ≠ 0) :
    multiplicity χ ρ = 1 ∧ multiplicity χ σ = 1 := by
  classical
  have hle := Finset.single_le_sum (s := Finset.univ) (a := χ)
    (f := fun η : IrreducibleCharacter k G => multiplicity η ρ * multiplicity η σ)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ χ)
  rw [← finrank_intertwining_eq_sum_multiplicities, hd] at hle
  exact mul_eq_one.mp (Nat.le_antisymm hle (Nat.pos_of_ne_zero (mul_ne_zero hρ hσ)))

theorem existsUnique_common_constituent
    (hd : Module.finrank k (ρ.IntertwiningMap σ) = 1) :
    ∃! χ : IrreducibleCharacter k G, multiplicity χ ρ ≠ 0 ∧ multiplicity χ σ ≠ 0 := by
  classical
  let t := fun χ : IrreducibleCharacter k G => multiplicity χ ρ * multiplicity χ σ
  have hs : ∑ χ, t χ = 1 := (finrank_intertwining_eq_sum_multiplicities ρ σ).symm.trans hd
  have he : ∃ χ, t χ ≠ 0 := by
    by_contra! h
    have hz : ∑ χ, t χ = 0 := Finset.sum_eq_zero (fun χ _ => h χ)
    omega
  obtain ⟨χ, hχ⟩ := he
  refine ⟨χ, mul_ne_zero_iff.mp hχ, ?_⟩
  intro η hη
  by_contra hne
  have hp : t η ≠ 0 := mul_ne_zero hη.1 hη.2
  have he := Finset.sum_erase_add (Finset.univ : Finset (IrreducibleCharacter k G))
    t (Finset.mem_univ χ)
  have hle : t η ≤ ∑ ζ ∈ Finset.univ.erase χ, t ζ :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp [hne])
  rw [hs] at he
  omega

open Classical in
/-- The common constituent and the other constituent, as in the source's
inductive choice. The other does not occur in the comparison representation.
-/
theorem exists_common_and_other_constituents
    (hρ : Module.finrank k (ρ.IntertwiningMap ρ) = 2)
    (hρσ : Module.finrank k (ρ.IntertwiningMap σ) = 1) :
    ∃ χ η : IrreducibleCharacter k G, χ ≠ η ∧
      Nonempty (ρ.Equiv (χ.representation.prod η.representation)) ∧
      multiplicity χ ρ = 1 ∧ multiplicity χ σ = 1 ∧
      multiplicity η ρ = 1 ∧ multiplicity η σ = 0 ∧
      (∀ ζ, multiplicity ζ ρ = if ζ = χ ∨ ζ = η then 1 else 0) := by
  classical
  obtain ⟨χ, hχ, huχ⟩ := existsUnique_common_constituent ρ σ hρσ
  obtain ⟨η, hη, huη⟩ := existsUnique_other_constituent ρ hρ χ hχ.1
  have hmχ := common_multiplicities_of_finrank_intertwining_eq_one ρ σ hρσ χ hχ.1 hχ.2
  have hmη : multiplicity η ρ = 1 := by
    have hle := multiplicity_le_one_of_finrank_end_eq_two ρ hρ η
    omega
  have hzη : multiplicity η σ = 0 := by
    by_contra hn
    exact hη.1 (huχ η ⟨hη.2, hn⟩)
  have hm (ζ : IrreducibleCharacter k G) :
      multiplicity ζ ρ = if ζ = χ ∨ ζ = η then 1 else 0 := by
    by_cases hζ : ζ = χ ∨ ζ = η
    · rw [ite_eq_left hζ]
      rcases hζ with rfl | rfl
      · exact hmχ.1
      · exact hmη
    · rw [ite_eq_right hζ]
      by_contra hn
      exact hζ (Or.inr (huη ζ ⟨fun he => hζ (Or.inl he), hn⟩))
  exact ⟨χ, η, hη.1.symm,
    nonempty_equiv_prod_of_multiplicity_pair ρ χ η hη.1.symm hm,
    hmχ.1, hmχ.2, hmη, hzη, hm⟩

end FiniteGeneralLinear
