module

public import FiniteGeneralLinear.FiniteGroup.Constituents.Multiplicity

/-!
# Characters determine finite-group representations

The proof splits off a common irreducible constituent and proceeds by induction
on dimension. This is used when comparing different orders of parabolic factors.

## References

- Related equivalence and character criteria: Carmon2023, §2.1,
Theorems 2.5–2.7; Theorem 3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G U V W : Type*} [Field k] [Group G] [Finite G] [CharZero k]
  [AddCommGroup U] [Module k U] [Module.Finite k U]
  [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Module.Finite k W]

/-- Changing the target to a representation with the same character preserves
intertwining dimension.
-/
theorem finrank_intertwining_character_congr_right (τ : Representation k G U)
    (ρ : Representation k G V) (σ : Representation k G W) (h : ρ.character = σ.character) :
    Module.finrank k (τ.IntertwiningMap ρ) = Module.finrank k (τ.IntertwiningMap σ) := by
  let := Fintype.ofFinite G
  let : Invertible (Nat.card G : k) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  apply Nat.cast_injective (R := k)
  rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank,
    ← Representation.card_inv_mul_sum_char_mul_char_eq_finrank, h]

/-- Changing the source to a representation with the same character preserves
intertwining dimension.
-/
theorem finrank_intertwining_character_congr_left (τ : Representation k G U)
    (ρ : Representation k G V) (σ : Representation k G W) (h : ρ.character = σ.character) :
    Module.finrank k (ρ.IntertwiningMap τ) = Module.finrank k (σ.IntertwiningMap τ) := by
  let := Fintype.ofFinite G
  let : Invertible (Nat.card G : k) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  apply Nat.cast_injective (R := k)
  rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank,
    ← Representation.card_inv_mul_sum_char_mul_char_eq_finrank, h]

/-- Finite-dimensional characteristic-zero representations of a finite group are
isomorphic if and only if their characters agree.
-/
theorem representation_equiv_iff_character_eq (ρ : Representation k G V)
    (σ : Representation k G W) : Nonempty (ρ.Equiv σ) ↔ ρ.character = σ.character := by
  constructor
  · rintro ⟨e⟩
    exact Representation.char_iso e
  · intro hchar
    suffices ∀ d, Module.finrank k V = d → Nonempty (ρ.Equiv σ) from this _ rfl
    intro d hd
    induction d using Nat.strong_induction_on generalizing V W with | ind d ih =>
    cases subsingleton_or_nontrivial V with
    | inl hV =>
      let := hV
      have hdim : Module.finrank k W = 0 := by
        have h := congrFun hchar 1
        simpa only [Representation.char_one, Module.finrank_eq_zero_of_subsingleton,
          Nat.cast_zero, eq_comm, Nat.cast_eq_zero] using h
      let := Module.finrank_zero_iff.mp hdim
      exact ⟨Representation.Equiv.mk (LinearEquiv.ofSubsingleton V W)
        (fun _ => Subsingleton.elim _ _)⟩
    | inr hV =>
      let := hV
      let : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
      obtain ⟨S, hS⟩ := exists_irreducible_subrepresentation ρ
      let := hS
      have hpos : 0 < Module.finrank k (S.toRepresentation.IntertwiningMap ρ) :=
        (Module.finrank_pos_iff_exists_ne_zero (R := k)).mpr
          ⟨subrepresentationInclusion S, subrepresentationInclusion_ne_zero ρ S⟩
      rw [finrank_intertwining_character_congr_right S.toRepresentation ρ σ hchar] at hpos
      obtain ⟨A, hA⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k)).mp hpos
      have hAi := (Representation.IsIrreducible.injective_or_eq_zero A).resolve_right hA
      let T := A.range
      let e : S.toRepresentation.Equiv T.toRepresentation := intertwinerRangeEquiv A hAi
      obtain ⟨S', hSS'⟩ := exists_isCompl S
      obtain ⟨T', hTT'⟩ := exists_isCompl T
      have hS0 : S.toSubmodule ≠ ⊥ :=
        S.toSubmodule.nontrivial_iff_ne_bot.mp (irreducible_nontrivial S.toRepresentation)
      have hS'top : S'.toSubmodule ≠ ⊤ := by
        intro htop
        have hdis := (subrepresentation_isCompl hSS').disjoint
        rw [htop, disjoint_top] at hdis
        exact hS0 hdis
      have hdim : Module.finrank k S'.toSubmodule < d :=
        (Submodule.finrank_lt hS'top).trans_eq hd
      have hrest : S'.toRepresentation.character = T'.toRepresentation.character := by
        have h := hchar
        rw [character_eq_add_of_isCompl ρ S S' hSS',
          character_eq_add_of_isCompl σ T T' hTT', Representation.char_iso e] at h
        exact add_left_cancel h
      obtain ⟨e'⟩ := ih _ hdim S'.toRepresentation T'.toRepresentation hrest rfl
      exact ⟨(subrepresentationComplementEquiv S S' hSS').symm.trans
        ((representationProdEquiv e e').trans (subrepresentationComplementEquiv T T' hTT'))⟩

end FiniteGeneralLinear
