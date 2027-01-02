module

public import FiniteGeneralLinear.FiniteGroup.Constituents.Multiplicity

/-! # Commutative endomorphism algebras and multiplicity one

## References

- Carmon2023, §4.2, Proposition 4.18; Math738Lectures, Theorem 6.2.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V W : Type*} [Field k] [Group G] [Finite G] [CharZero k] [IsAlgClosed k]
  [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Module.Finite k W]

/-- A representation is multiplicity free if every irreducible occurs at most once. -/
def IsMultiplicityFree (ρ : Representation k G V) : Prop :=
  ∀ χ : IrreducibleCharacter k G, multiplicity χ ρ ≤ 1

omit [Module.Finite k V] in
/-- A commutative endomorphism algebra bounds every irreducible multiplicity by one. -/
theorem finrank_hom_le_one_of_end_commutative (ρ : Representation k G V)
    (hρ : ∀ A B : ρ.IntertwiningMap ρ, A * B = B * A)
    (σ : Representation k G W) [Representation.IsIrreducible σ] :
    Module.finrank k (σ.IntertwiningMap ρ) ≤ 1 := by
  classical
  by_cases hz : ∀ A : σ.IntertwiningMap ρ, A = 0
  · let : Subsingleton (σ.IntertwiningMap ρ) := ⟨fun A B => (hz A).trans (hz B).symm⟩
    simp [Module.finrank_eq_zero_of_subsingleton]
  · push Not at hz
    obtain ⟨A, hA⟩ := hz
    have hAi := (Representation.IsIrreducible.injective_or_eq_zero A).resolve_right hA
    obtain ⟨B, hB⟩ := exists_intertwining_retraction σ ρ A hAi
    have hBA (v : W) : B (A v) = v :=
      congrArg (fun T : σ.IntertwiningMap σ => T v) hB
    apply finrank_le_one A
    intro C
    obtain ⟨c, hc⟩ :=
      Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
        (ρ := σ) |>.surjective (B.comp C)
    have hc' (v : W) : B (C v) = c • v := by
      have ht := congrArg (fun T : σ.IntertwiningMap σ => T v) hc
      simpa [Representation.IntertwiningMap.algebraMap_apply] using ht.symm
    refine ⟨c, ?_⟩
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    have hh := congrArg (fun T : ρ.IntertwiningMap ρ => T (A v))
      (hρ (A.comp B) (C.comp B))
    change A (B (C (B (A v)))) = C (B (A (B (A v)))) at hh
    rw [hBA, hBA, hc', map_smul] at hh
    exact hh

omit [Module.Finite k V] in
/-- Commutativity of the equivariant endomorphism algebra implies multiplicity freeness. -/
theorem multiplicityFree_of_end_commutative (ρ : Representation k G V)
    (hρ : ∀ A B : ρ.IntertwiningMap ρ, A * B = B * A) : IsMultiplicityFree ρ :=
  fun χ => finrank_hom_le_one_of_end_commutative ρ hρ χ.representation

end FiniteGeneralLinear
