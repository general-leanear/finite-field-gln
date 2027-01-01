module

public import FiniteGeneralLinear.FiniteGroup.Representations.RepresentationEquivalences

/-! # Pulling back along a surjective group homomorphism

The image acts through the same operators, so its subrepresentation
lattice and its irreducibility are unchanged. This applies in particular
to inflation from a Levi quotient.

## References

- Related restriction through a quotient: Carmon2023, §2.1, Theorems
2.5–2.7.
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {k G H V : Type*} [Field k] [Group G] [Group H]
  [AddCommGroup V] [Module k V]

/-- Pullback along a surjective group homomorphism preserves the lattice of invariant subspaces. -/
def subrepresentationCompSurjectiveEquiv (p : H →* G) (hp : Function.Surjective p)
    (ρ : Representation k G V) : Subrepresentation ρ ≃o Subrepresentation (ρ.comp p) where
  toFun S := ⟨S.toSubmodule, fun h => S.apply_mem_toSubmodule (p h)⟩
  invFun T := ⟨T.toSubmodule, fun g v hv => by
    obtain ⟨h, rfl⟩ := hp g
    exact T.apply_mem_toSubmodule h hv⟩
  left_inv S := by cases S; rfl
  right_inv T := by cases T; rfl
  map_rel_iff' := Iff.rfl

/-- Pullback along a surjective group homomorphism preserves and reflects irreducibility. -/
theorem irreducible_comp_surjective_iff (p : H →* G) (hp : Function.Surjective p)
    (ρ : Representation k G V) :
    Representation.IsIrreducible ρ ↔ Representation.IsIrreducible (ρ.comp p) :=
  (subrepresentationCompSurjectiveEquiv p hp ρ).isSimpleOrder_iff

end FiniteGeneralLinear
