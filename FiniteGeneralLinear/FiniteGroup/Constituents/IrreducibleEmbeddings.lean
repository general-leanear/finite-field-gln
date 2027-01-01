module

public import FiniteGeneralLinear.FiniteGroup.Constituents.Constituents

/-!
# Embeddings and irreducible multiplicities

## References

- Related embeddings of irreducible constituents: Carmon2023, §2.1,
Theorem 2.5; Theorem 3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Module.Finite k W]
  {ρ : Representation k G V} {σ : Representation k G W}

/-- An embedding of a nonzero representation gives positive intertwining dimension. -/
theorem IsSubrepresentation.finrank_ne_zero [Nontrivial V] (h : IsSubrepresentation ρ σ) :
    Module.finrank k (ρ.IntertwiningMap σ) ≠ 0 := by
  obtain ⟨A, hA⟩ := h
  apply Nat.ne_of_gt
  apply (Module.finrank_pos_iff_exists_ne_zero (R := k)).mpr
  refine ⟨A, ?_⟩
  intro hz
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  apply hv
  apply hA
  simp [hz]

/-- A nonzero multiplicity of an irreducible gives an embedding. -/
theorem isSubrepresentation_of_finrank_ne_zero [Representation.IsIrreducible ρ]
    (h : Module.finrank k (ρ.IntertwiningMap σ) ≠ 0) : IsSubrepresentation ρ σ := by
  obtain ⟨A, hA⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k)).mp (Nat.pos_of_ne_zero h)
  exact ⟨A, (Representation.IsIrreducible.injective_or_eq_zero A).resolve_right hA⟩

/-- An embedding between irreducibles is an equivalence. -/
theorem IsSubrepresentation.nonempty_equiv [Representation.IsIrreducible ρ]
    [Representation.IsIrreducible σ] (h : IsSubrepresentation ρ σ) : Nonempty (ρ.Equiv σ) := by
  let := irreducible_nontrivial ρ
  obtain ⟨A, hA⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k)).mp
    (Nat.pos_of_ne_zero h.finrank_ne_zero)
  exact ⟨A.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero A).resolve_right hA)⟩

end FiniteGeneralLinear
