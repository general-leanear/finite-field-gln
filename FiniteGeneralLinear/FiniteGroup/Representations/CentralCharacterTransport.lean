module

public import FiniteGeneralLinear.FiniteGroup.Representations.CentralCharacter
public import FiniteGeneralLinear.FiniteGroup.Constituents.SubrepresentationFunctors

/-! # Central characters under embeddings and equivalences

## References

- Related central-character transport: Math738Lectures, §“Bessel functions,” and Lemma 6.3;
  Carmon2023, §4.2.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G Z V W : Type*} [Field k] [IsAlgClosed k] [Group G] [Group Z]
  [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W]
  (ρ : Representation k G V) [Representation.IsIrreducible ρ]
  (σ : Representation k G W)
  (z : Z →* G) (hz : ∀ a g, z a * g = g * z a)

/-- An irreducible subrepresentation inherits a specified central scalar action. -/
theorem centralCharacterAlong_eq_of_subrepresentation
    (h : IsSubrepresentation ρ σ) (χ : Character k Z)
    (hχ : ∀ a, σ (z a) = (χ a : k) • 1) : centralCharacterAlong ρ z hz = χ := by
  let := irreducible_nontrivial ρ
  obtain ⟨A, hA⟩ := h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hAv : A v ≠ 0 := fun h => hv (hA (h.trans (map_zero A).symm))
  apply MonoidHom.ext
  intro a
  apply Units.ext
  apply smul_left_injective k hAv
  have he := congrArg (fun L : V →ₗ[k] W => L v) (A.isIntertwining' (z a))
  rw [centralCharacterAlong_action ρ z hz, hχ] at he
  change A ((centralCharacterAlong ρ z hz a : k) • v) = (χ a : k) • A v at he
  rw [map_smul] at he
  exact he

variable [Module.Finite k W] [Representation.IsIrreducible σ]

/-- Equivalent representations have the same central character along a fixed central
homomorphism. -/
theorem centralCharacterAlong_equiv (e : ρ.Equiv σ) :
    centralCharacterAlong ρ z hz = centralCharacterAlong σ z hz :=
  centralCharacterAlong_eq_of_subrepresentation ρ σ z hz
    (IsSubrepresentation.of_equiv e) _ (centralCharacterAlong_action σ z hz)

end FiniteGeneralLinear
