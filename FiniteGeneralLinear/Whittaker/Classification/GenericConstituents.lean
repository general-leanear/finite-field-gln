module

public import FiniteGeneralLinear.Whittaker.Models.MultiplicityOne
public import FiniteGeneralLinear.FiniteGroup.Constituents.IrreducibleEmbeddings

/-! # Whittaker multiplicities and generic constituents

## References

- Math738Lectures, Theorem 6.10 and Corollary 6.12.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F V : Type*} [Field F] [Finite F] {n : ℕ}
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

omit [Finite F] in
/-- Genericity is equivalent to positive Whittaker dimension for a finite-dimensional
representation. -/
theorem isGeneric_iff_finrank_ne_zero (π : Representation ℂ (GeneralLinear n F) V)
    (ψ : AddChar F ℂ) : IsGeneric π ψ ↔ Module.finrank ℂ (vectors π ψ) ≠ 0 := by
  change vectors π ψ ≠ ⊥ ↔ _
  rw [← Submodule.nontrivial_iff_ne_bot, ← Module.finrank_pos_iff (R := ℂ), Nat.pos_iff_ne_zero]

/-- Whittaker multiplicity is additive over irreducible constituents. -/
theorem finrank_vectors_eq_sum (π : Representation ℂ (GeneralLinear n F) V) (ψ : AddChar F ℂ) :
    Module.finrank ℂ (vectors π ψ) = ∑ χ : IrreducibleCharacter ℂ (GeneralLinear n F),
      multiplicity χ π * Module.finrank ℂ (vectors χ.representation ψ) := by
  rw [← finrank_gelfandGraev_hom π ψ, finrank_intertwining_eq_sum_multiplicities]
  apply Finset.sum_congr rfl
  intro χ _
  congr 1
  exact finrank_gelfandGraev_hom χ.representation ψ

/-- Every representation of Whittaker type has a unique generic irreducible constituent. -/
theorem existsUnique_generic_constituent (π : Representation ℂ (GeneralLinear n F) V)
    (ψ : AddChar F ℂ) (hπ : IsWhittakerType π ψ) :
    ∃! χ : IrreducibleCharacter ℂ (GeneralLinear n F),
      IsSubrepresentation χ.representation π ∧ IsGeneric χ.representation ψ := by
  classical
  let t (χ : IrreducibleCharacter ℂ (GeneralLinear n F)) :=
    multiplicity χ π * Module.finrank ℂ (vectors χ.representation ψ)
  have hs : ∑ χ, t χ = 1 := (finrank_vectors_eq_sum π ψ).symm.trans hπ
  have he : ∃ χ, t χ ≠ 0 := by
    by_contra! h
    have hz : ∑ χ, t χ = 0 := Finset.sum_eq_zero (fun χ _ => h χ)
    omega
  obtain ⟨χ, hχ⟩ := he
  have hχm : multiplicity χ π ≠ 0 := (mul_ne_zero_iff.mp hχ).1
  have hχg : IsGeneric χ.representation ψ := (isGeneric_iff_finrank_ne_zero _ ψ).mpr
    (mul_ne_zero_iff.mp hχ).2
  refine ⟨χ, ⟨isSubrepresentation_of_finrank_ne_zero hχm, hχg⟩, ?_⟩
  intro η hη
  by_contra hne
  let := irreducible_nontrivial η.representation
  have hηm : multiplicity η π ≠ 0 := hη.1.finrank_ne_zero
  have hηg := (isGeneric_iff_finrank_ne_zero η.representation ψ).mp hη.2
  have hηt : t η ≠ 0 := mul_ne_zero hηm hηg
  have he := Finset.sum_erase_add (Finset.univ : Finset (IrreducibleCharacter ℂ
    (GeneralLinear n F))) t (Finset.mem_univ χ)
  have hle : t η ≤ ∑ a ∈ Finset.univ.erase χ, t a :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp [hne])
  rw [hs] at he
  omega

end FiniteGeneralLinear.Whittaker
