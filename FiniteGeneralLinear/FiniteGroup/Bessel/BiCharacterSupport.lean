module

public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.GelfandTrick

/-! # Extension by zero and the irreducibility criterion for character induction

## References

- Related bi-Whittaker support: Carmon2023, §§4.1–4.2; Moshe2008,
Chapter 5, Whittaker models;
  Math738Lectures, Chapter 6, “Whittaker vectors.”
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G : Type*} [Field k] [Group G] {H M : Subgroup G}

open Classical in
/-- Extend a scalar function from a subgroup by zero. -/
def subgroupExtendZero (M : Subgroup G) (f : M → k) (g : G) : k :=
  if hg : g ∈ M then f ⟨g, hg⟩ else 0

/-- Extension by zero agrees with the original function on the subgroup. -/
@[simp]
theorem subgroupExtendZero_apply (M : Subgroup G) (f : M → k) (g : M) :
    subgroupExtendZero M f g.val = f g := by simp [subgroupExtendZero]

/-- Extending by zero preserves two-sided character covariance. -/
theorem IsBiCharacter.extendZero (hHM : H ≤ M) (χ : Character k H) (f : M → k)
    (hf : IsBiCharacter (χ.comp (Subgroup.subgroupOfEquivOfLe hHM).toMonoidHom) f) :
    IsBiCharacter χ (subgroupExtendZero M f) := by
  classical
  intro a b g
  let a' : H.subgroupOf M := ⟨⟨a.val, hHM a.property⟩, a.property⟩
  let b' : H.subgroupOf M := ⟨⟨b.val, hHM b.property⟩, b.property⟩
  by_cases hg : g ∈ M
  · have hp : a.val * g * b.val ∈ M :=
      M.mul_mem (M.mul_mem (hHM a.property) hg) (hHM b.property)
    simp only [subgroupExtendZero, dite_eq_left hg, dite_eq_left hp]
    exact hf a' b' ⟨g, hg⟩
  · have hp : a.val * g * b.val ∉ M := by
      intro hp
      exact hg ((M.mul_mem_cancel_left (hHM a.property)).mp
        ((M.mul_mem_cancel_right (hHM b.property)).mp hp))
    simp only [subgroupExtendZero, dite_eq_right hg, dite_eq_right hp, mul_zero]

/-- If every bi-character function is supported on the inducing subgroup,
the induced representation is irreducible.
-/
theorem induced_irreducible_of_bi_support [Finite G] [CharZero k] (χ : Character k H)
    (hs : ∀ f : G → k, IsBiCharacter χ f → ∀ g, f g ≠ 0 → g ∈ H) :
    Representation.IsIrreducible (induced H (characterRepresentation χ)) := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite H
  let ρ := characterRepresentation χ
  let δ := inductionDelta ρ (1 : k)
  have hδ : δ.val 1 = 1 := by
    change (inductionDelta ρ 1).val (1 : H).val = 1
    rw [inductionDelta_apply_mem, ρ.map_one]
    rfl
  have hone : (1 : (induced H ρ).IntertwiningMap (induced H ρ)) ≠ 0 := by
    intro h
    have he := congrArg (fun A : (induced H ρ).IntertwiningMap (induced H ρ) => (A δ).val 1) h
    change δ.val 1 = 0 at he
    rw [hδ] at he
    exact one_ne_zero he
  apply irreducible_of_finrank_end_eq_one
  apply finrank_eq_one (R := k) (M := (induced H ρ).IntertwiningMap (induced H ρ)) _ hone
  intro A
  let T := kernelOfIntertwiner ρ ρ A
  let f : G → k := fun g => T.val g 1
  have hf : IsBiCharacter χ f := scalarKernel_isBiCharacter χ T
  refine ⟨f 1, ?_⟩
  apply kernelOfIntertwiner_injective ρ ρ
  apply Subtype.ext
  funext g
  ext
  change f 1 * δ.val g = f g
  by_cases hg : g ∈ H
  · have he := hf.left ⟨g, hg⟩ 1
    simp only [mul_one] at he
    have hd : δ.val g = (χ ⟨g, hg⟩ : k) := by
      change (inductionDelta ρ 1).val (⟨g, hg⟩ : H).val = _
      rw [inductionDelta_apply_mem]
      exact mul_one _
    rw [hd, he, mul_comm]
  · have hz : f g = 0 := by by_contra hn; exact hg (hs f hf g hn)
    have hd : δ.val g = 0 := inductionDelta_apply_not_mem ρ 1 g hg
    rw [hd, hz, mul_zero]

end FiniteGeneralLinear
