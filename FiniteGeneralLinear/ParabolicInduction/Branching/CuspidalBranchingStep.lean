module

public import FiniteGeneralLinear.ParabolicInduction.Branching.CuspidalBranchingIdentity
public import FiniteGeneralLinear.FiniteGroup.Constituents.CommonConstituents

/-! # The local induction step in Carmon's Section 5.1

The unique-predecessor property evaluates the crossed table to one in
both the norm and mixed calculation. The common constituent and the
other constituent are then selected from the actual induced representation.
The other constituent again has a unique predecessor, by the final
two-table argument in the source's induction.

## References

- Carmon2023, §5.1, branching tables (5.1)–(5.2), and Lemmas 5.2–5.4
(cuspidal Speh and Steinberg
  induction).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.CuspidalBranching

variable {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
  {F : Type*} [Field F] [Finite F]

/-- The dependent two-element family with irreducible characters `ξ` and `ρ` on the two blocks. -/
def factorFamily (ξ : IrreducibleCharacter ℂ (GeneralLinear a F))
    (ρ : IrreducibleCharacter ℂ (GeneralLinear b F)) :
    ∀ i : Fin 2, IrreducibleCharacter ℂ (GeneralLinear ((composition ha hb).blocksFun i) F) :=
  (piFinTwoEquiv _).symm ⟨ξ, ρ⟩

/-- The function space for the positive two-block induction. -/
abbrev SuccessorSpace (ξ : IrreducibleCharacter ℂ (GeneralLinear a F))
    (ρ : IrreducibleCharacter ℂ (GeneralLinear b F)) :=
  ParabolicInductionSpace (composition ha hb)
    (externalTensorFamily (fun i => (factorFamily ha hb ξ ρ i).representation))

/-- The actual induction `ξ ◦ ρ`, in the positive two-block composition. -/
abbrev successorInduction (ξ : IrreducibleCharacter ℂ (GeneralLinear a F))
    (ρ : IrreducibleCharacter ℂ (GeneralLinear b F)) :
    Representation ℂ (GeneralLinear (a + b) F) (SuccessorSpace ha hb ξ ρ) :=
  parabolicProduct (composition ha hb)
    (fun i => (factorFamily ha hb ξ ρ i).representation)

variable (hba : b ≤ a)
  (ξ ξ' : IrreducibleCharacter ℂ (GeneralLinear a F))
  (ρ : IrreducibleCharacter ℂ (GeneralLinear b F))
  (hc : IsCuspidal ρ.representation)
  (κ : IrreducibleCharacter ℂ (GeneralLinear (a - b) F))

include hc

open Classical in
theorem successor_finrank_end_eq_two_of_unique_predecessor
    (hp : ∀ η : IrreducibleCharacter ℂ (GeneralLinear (a - b) F),
      Module.finrank ℂ (ξ.representation.IntertwiningMap
        (predecessorInduction ha hb hba η ρ)) = if η = κ then 1 else 0) :
    Module.finrank ℂ ((successorInduction ha hb ξ ρ).IntertwiningMap
      (successorInduction ha hb ξ ρ)) = 2 := by
  classical
  have he := parabolic_finrank_end_eq_predecessors ha hb hba
    (factorFamily ha hb ξ ρ) hc
  change Module.finrank ℂ ((successorInduction ha hb ξ ρ).IntertwiningMap
      (successorInduction ha hb ξ ρ)) =
    1 + ∑ η, Module.finrank ℂ (ξ.representation.IntertwiningMap
      (predecessorInduction ha hb hba η ρ)) ^ 2 at he
  rw [he]
  simp [hp]

open Classical in
theorem successor_intertwining_eq_one_of_unique_predecessor (hne : ξ ≠ ξ')
    (hp : ∀ η : IrreducibleCharacter ℂ (GeneralLinear (a - b) F),
      Module.finrank ℂ (ξ.representation.IntertwiningMap
        (predecessorInduction ha hb hba η ρ)) = if η = κ then 1 else 0)
    (hm : Module.finrank ℂ (ξ'.representation.IntertwiningMap
      (predecessorInduction ha hb hba κ ρ)) = 1) :
    Module.finrank ℂ ((successorInduction ha hb ξ ρ).IntertwiningMap
      (successorInduction ha hb ξ' ρ)) = 1 := by
  classical
  have he := parabolic_intertwining_eq_predecessors ha hb hba
    (factorFamily ha hb ξ ρ) (factorFamily ha hb ξ' ρ) hc
  change Module.finrank ℂ ((successorInduction ha hb ξ ρ).IntertwiningMap
      (successorInduction ha hb ξ' ρ)) =
    (if ξ = ξ' then 1 else 0) * (if ρ = ρ then 1 else 0) +
      ∑ η, Module.finrank ℂ (ξ.representation.IntertwiningMap
        (predecessorInduction ha hb hba η ρ)) *
        Module.finrank ℂ (ξ'.representation.IntertwiningMap
          (predecessorInduction ha hb hba η ρ)) at he
  rw [he]
  simp [hne, hp, hm]

open Classical in
/-- The last paragraph of the inductive step: the other constituent can
only occur above the specified predecessor.
-/
theorem new_constituent_unique_predecessor
    (hp : ∀ η : IrreducibleCharacter ℂ (GeneralLinear (a - b) F),
      Module.finrank ℂ (ξ.representation.IntertwiningMap
        (predecessorInduction ha hb hba η ρ)) = if η = κ then 1 else 0)
    (hprev : ∀ σ : IrreducibleCharacter ℂ (GeneralLinear a F),
      multiplicity σ (predecessorInduction ha hb hba κ ρ) =
        if σ = ξ ∨ σ = ξ' then 1 else 0)
    (ζ : IrreducibleCharacter ℂ (GeneralLinear (a + b) F))
    (hζ : multiplicity ζ (successorInduction ha hb ξ ρ) = 1)
    (hζ' : multiplicity ζ (successorInduction ha hb ξ' ρ) = 0)
    (σ : IrreducibleCharacter ℂ (GeneralLinear a F)) :
    multiplicity ζ (successorInduction ha hb σ ρ) = if σ = ξ then 1 else 0 := by
  classical
  by_cases hs : σ = ξ
  · subst σ
    simpa using hζ
  · rw [ite_eq_right hs]
    by_contra hn
    have hpos := finrank_intertwining_pos_of_common_constituent
      (V := SuccessorSpace ha hb ξ ρ) (W := SuccessorSpace ha hb σ ρ)
      (successorInduction ha hb ξ ρ) (successorInduction ha hb σ ρ) ζ
      (by rw [hζ]; decide) hn
    have he := parabolic_intertwining_eq_predecessors ha hb hba
      (factorFamily ha hb ξ ρ) (factorFamily ha hb σ ρ) hc
    change Module.finrank ℂ ((successorInduction ha hb ξ ρ).IntertwiningMap
        (successorInduction ha hb σ ρ)) =
      (if ξ = σ then 1 else 0) * (if ρ = ρ then 1 else 0) +
        ∑ η, Module.finrank ℂ (ξ.representation.IntertwiningMap
          (predecessorInduction ha hb hba η ρ)) *
          Module.finrank ℂ (σ.representation.IntertwiningMap
            (predecessorInduction ha hb hba η ρ)) at he
    have he' : Module.finrank ℂ ((successorInduction ha hb ξ ρ).IntertwiningMap
        (successorInduction ha hb σ ρ)) =
        multiplicity σ (predecessorInduction ha hb hba κ ρ) := by
      simpa [Ne.symm hs, hp, multiplicity] using he
    rw [he', hprev] at hpos
    have hs' : σ = ξ' := by
      by_contra hh
      simp [hs, hh] at hpos
    subst σ
    exact hn hζ'

open Classical in
/-- Given the preceding two-constituent decomposition and unique predecessor,
the actual next induction has the source's new and common constituents,
and the new constituent satisfies the same predecessor property.
-/
theorem exists_next_branching_pair (hne : ξ ≠ ξ')
    (hp : ∀ η : IrreducibleCharacter ℂ (GeneralLinear (a - b) F),
      Module.finrank ℂ (ξ.representation.IntertwiningMap
        (predecessorInduction ha hb hba η ρ)) = if η = κ then 1 else 0)
    (hprev : ∀ σ : IrreducibleCharacter ℂ (GeneralLinear a F),
      multiplicity σ (predecessorInduction ha hb hba κ ρ) =
        if σ = ξ ∨ σ = ξ' then 1 else 0) :
    ∃ ζ ζ' : IrreducibleCharacter ℂ (GeneralLinear (a + b) F), ζ ≠ ζ' ∧
      Nonempty ((successorInduction ha hb ξ ρ).Equiv
        (ζ.representation.prod ζ'.representation)) ∧
      (∀ η, multiplicity η (successorInduction ha hb ξ ρ) =
        if η = ζ ∨ η = ζ' then 1 else 0) ∧
      multiplicity ζ (successorInduction ha hb ξ' ρ) = 0 ∧
      multiplicity ζ' (successorInduction ha hb ξ' ρ) = 1 ∧
      (∀ σ : IrreducibleCharacter ℂ (GeneralLinear a F),
        multiplicity ζ (successorInduction ha hb σ ρ) = if σ = ξ then 1 else 0) := by
  classical
  have hnorm := successor_finrank_end_eq_two_of_unique_predecessor ha hb hba ξ ρ hc κ hp
  have hm : Module.finrank ℂ (ξ'.representation.IntertwiningMap
      (predecessorInduction ha hb hba κ ρ)) = 1 := by
    change multiplicity ξ' _ = 1
    simp [hprev]
  have hmix := successor_intertwining_eq_one_of_unique_predecessor
    ha hb hba ξ ξ' ρ hc κ hne hp hm
  obtain ⟨ζ', ζ, hneζ, _, hζ'₀, hζ'₁, hζ₀, hζ₁, hmζ⟩ :=
    exists_common_and_other_constituents
      (V := SuccessorSpace ha hb ξ ρ) (W := SuccessorSpace ha hb ξ' ρ)
      (successorInduction ha hb ξ ρ) (successorInduction ha hb ξ' ρ) hnorm hmix
  have hmζ' (η : IrreducibleCharacter ℂ (GeneralLinear (a + b) F)) :
      multiplicity η (successorInduction ha hb ξ ρ) =
        if η = ζ ∨ η = ζ' then 1 else 0 := by simpa only [or_comm] using hmζ η
  exact ⟨ζ, ζ', hneζ.symm,
    nonempty_equiv_prod_of_multiplicity_pair (V := SuccessorSpace ha hb ξ ρ)
      (successorInduction ha hb ξ ρ)
      ζ ζ' hneζ.symm hmζ', hmζ', hζ₁, hζ'₁,
    new_constituent_unique_predecessor ha hb hba ξ ξ' ρ hc κ hp hprev ζ hζ₀ hζ₁⟩

end FiniteGeneralLinear.CuspidalBranching
