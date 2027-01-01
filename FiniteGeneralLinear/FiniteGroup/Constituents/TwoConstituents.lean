module

public import FiniteGeneralLinear.FiniteGroup.Characters.CharacterEquivalence
public import FiniteGeneralLinear.FiniteGroup.Constituents.IrreducibleEmbeddings

/-! # The two-constituent consequence of endomorphism dimension two

The sum of squared constituent multiplicities is two. Thus there are
exactly two distinct constituents, each with multiplicity one. This is
the semisimple step repeatedly used in Carmon's Chapter 5
construction.

## References

- Related semisimple constituent decomposition: Carmon2023, §2.1,
character and intertwining-space
  preliminaries; Math738Lectures, Chapter 2, “Harmonic analysis for finite groups.”
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [Finite G]
  [AddCommGroup V] [Module k V] [Module.Finite k V]
  (ρ : Representation k G V)

theorem multiplicity_le_one_of_finrank_end_eq_two
    (hd : Module.finrank k (ρ.IntertwiningMap ρ) = 2) (χ : IrreducibleCharacter k G) :
    multiplicity χ ρ ≤ 1 := by
  classical
  have hle := Finset.single_le_sum (s := Finset.univ) (a := χ)
    (f := fun η : IrreducibleCharacter k G => multiplicity η ρ ^ 2)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ χ)
  rw [← finrank_end_eq_sum_sq_multiplicities, hd] at hle
  nlinarith

open Classical in
theorem exists_two_constituent_multiplicities
    (hd : Module.finrank k (ρ.IntertwiningMap ρ) = 2) :
    ∃ χ η : IrreducibleCharacter k G, χ ≠ η ∧
      ∀ ζ, multiplicity ζ ρ = if ζ = χ ∨ ζ = η then 1 else 0 := by
  classical
  let s := Finset.univ.filter (fun χ : IrreducibleCharacter k G => multiplicity χ ρ ≠ 0)
  have hm (χ : IrreducibleCharacter k G) : multiplicity χ ρ ^ 2 =
      if multiplicity χ ρ ≠ 0 then 1 else 0 := by
    have hle := multiplicity_le_one_of_finrank_end_eq_two ρ hd χ
    by_cases hz : multiplicity χ ρ = 0
    · simp only [hz, ne_eq, not_true_eq_false, ite_false, zero_pow (by decide : 2 ≠ 0)]
    · have he : multiplicity χ ρ = 1 := by omega
      simp [he]
  have hs : s.card = 2 := by
    have he := (finrank_end_eq_sum_sq_multiplicities ρ).symm.trans hd
    simpa only [hm, Finset.sum_boole, Nat.cast_id] using he
  obtain ⟨χ, η, hne, he⟩ := Finset.card_eq_two.mp hs
  refine ⟨χ, η, hne, fun ζ => ?_⟩
  have hz : multiplicity ζ ρ ≠ 0 ↔ ζ = χ ∨ ζ = η := by
    have hmem : ζ ∈ s ↔ multiplicity ζ ρ ≠ 0 := by simp [s]
    rw [he] at hmem
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem.symm
  by_cases hζ : ζ = χ ∨ ζ = η
  · rw [ite_eq_left hζ]
    have hp := hz.mpr hζ
    have hle := multiplicity_le_one_of_finrank_end_eq_two ρ hd ζ
    omega
  · rw [ite_eq_right hζ]
    exact not_not.mp (mt hz.mp hζ)

open Classical in
theorem nonempty_equiv_prod_of_multiplicity_pair (χ η : IrreducibleCharacter k G)
    (hne : χ ≠ η)
    (hm : ∀ ζ, multiplicity ζ ρ = if ζ = χ ∨ ζ = η then 1 else 0) :
    Nonempty (ρ.Equiv (χ.representation.prod η.representation)) := by
  classical
  apply (representation_equiv_iff_character_eq _ _).mpr
  rw [character_prod, IrreducibleCharacter.representation_character,
    IrreducibleCharacter.representation_character]
  funext g
  calc
    ρ.character g = ∑ ζ : IrreducibleCharacter k G, (multiplicity ζ ρ : k) * ζ.val g := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, multiplicity] using
        congrFun (character_eq_sum_irreducibles ρ) g
    _ = ∑ ζ ∈ ({χ, η} : Finset (IrreducibleCharacter k G)),
        (multiplicity ζ ρ : k) * ζ.val g := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro ζ _ hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [hm, ite_eq_right hz, Nat.cast_zero, zero_mul]
    _ = χ.val g + η.val g := by simp [hm, hne, Ne.symm hne]

open Classical in
/-- The actual representation splits as the two inequivalent irreducibles. -/
theorem exists_two_constituents_equiv
    (hd : Module.finrank k (ρ.IntertwiningMap ρ) = 2) :
    ∃ χ η : IrreducibleCharacter k G, χ ≠ η ∧
      Nonempty (ρ.Equiv (χ.representation.prod η.representation)) ∧
      (∀ ζ, multiplicity ζ ρ = if ζ = χ ∨ ζ = η then 1 else 0) := by
  classical
  obtain ⟨χ, η, hne, hm⟩ := exists_two_constituent_multiplicities ρ hd
  exact ⟨χ, η, hne, nonempty_equiv_prod_of_multiplicity_pair ρ χ η hne hm, hm⟩

/-- Once one constituent is specified, the other is uniquely determined. -/
theorem existsUnique_other_constituent
    (hd : Module.finrank k (ρ.IntertwiningMap ρ) = 2)
    (χ : IrreducibleCharacter k G) (hχ : multiplicity χ ρ ≠ 0) :
    ∃! η : IrreducibleCharacter k G, η ≠ χ ∧ multiplicity η ρ ≠ 0 := by
  classical
  obtain ⟨a, b, hab, hm⟩ := exists_two_constituent_multiplicities ρ hd
  have hc : χ = a ∨ χ = b := by
    by_contra hn
    exact hχ (by rw [hm, ite_eq_right hn])
  rcases hc with hca | hcb
  · subst χ
    refine ⟨b, ⟨hab.symm, by simp [hm]⟩, ?_⟩
    intro η hη
    have he : η = a ∨ η = b := by
      by_contra hn
      exact hη.2 (by rw [hm, ite_eq_right hn])
    exact he.resolve_left hη.1
  · subst χ
    refine ⟨a, ⟨hab, by simp [hm]⟩, ?_⟩
    intro η hη
    have he : η = a ∨ η = b := by
      by_contra hn
      exact hη.2 (by rw [hm, ite_eq_right hn])
    exact he.resolve_right hη.1

end FiniteGeneralLinear
