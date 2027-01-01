module

public import FiniteGeneralLinear.FiniteGroup.Constituents.Multiplicity
public import FiniteGeneralLinear.FiniteGroup.Constituents.Constituents

/-! # Multiplicity bounds from actual equivariant embeddings

## References

- Related multiplicity as an intertwiner dimension: Carmon2023,
§2.1, Theorem 2.5; Theorem 3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {K G U V W : Type*} [Field K] [Group G]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
  {ρ : Representation K G V} {σ : Representation K G W}

/-- Postcomposition by an embedding injects every intertwining space. -/
theorem IsSubrepresentation.finrank_intertwining_le [Module.Finite K U] [Module.Finite K W]
    (h : IsSubrepresentation ρ σ) (π : Representation K G U) :
    Module.finrank K (π.IntertwiningMap ρ) ≤ Module.finrank K (π.IntertwiningMap σ) := by
  obtain ⟨A, hA⟩ := h
  let L := Representation.IntertwiningMap.llcomp π ρ σ A
  have hL : Function.Injective L := by
    intro B C hBC
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    exact hA (congrArg (fun T : π.IntertwiningMap σ => T v) hBC)
  exact LinearMap.finrank_le_finrank_of_injective hL

/-- Embedding a representation into another can only increase each irreducible multiplicity. -/
theorem IsSubrepresentation.multiplicity_le [Module.Finite K W]
    (h : IsSubrepresentation ρ σ) (χ : IrreducibleCharacter K G) :
    multiplicity χ ρ ≤ multiplicity χ σ :=
  h.finrank_intertwining_le χ.representation

end FiniteGeneralLinear
