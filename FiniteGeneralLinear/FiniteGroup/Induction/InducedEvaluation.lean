module

public import FiniteGeneralLinear.FiniteGroup.Induction.CoinductionReciprocity
public import FiniteGeneralLinear.FiniteGroup.Constituents.Constituents

/-!
# Evaluation of nonzero invariant subspaces of an induced representation

For irreducible inducing data, evaluation at the identity maps every nonzero
invariant subspace onto the entire inducing space. This is the algebraic
separation statement used in the projection argument for Gauss sums.

## References

- Related evaluation in induction: Carmon2023, §2.1, Theorem 2.5
(Frobenius reciprocity); Theorem
  3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  (H : Subgroup G) (ρ : Representation k H V)

/-- Evaluate an invariant subspace of induction at the identity. -/
def inducedSubspaceEvaluation (S : Subrepresentation (induced H ρ)) :
    Representation.IntertwiningMap (S.toRepresentation.comp H.subtype) ρ :=
  (coindHomEquiv (V := S.toSubmodule) (W := V) H.subtype S.toRepresentation ρ)
    (subrepresentationInclusion S)

/-- Evaluation is nonzero on every nonzero invariant subspace. -/
theorem inducedSubspaceEvaluation_ne_zero (S : Subrepresentation (induced H ρ))
    (hS : S ≠ ⊥) : inducedSubspaceEvaluation H ρ S ≠ 0 := by
  intro he
  apply hS
  apply bot_unique
  intro f hf
  have hz : f = 0 := by
    apply Subtype.ext
    funext g
    let fg : S.toSubmodule := ⟨induced H ρ g f, S.apply_mem_toSubmodule g hf⟩
    have h := congrArg (fun A : Representation.IntertwiningMap
      (S.toRepresentation.comp H.subtype) ρ => A fg) he
    change f.val (1 * g) = 0 at h
    simpa using h
  rw [hz]
  exact (⊥ : Subrepresentation (induced H ρ)).toSubmodule.zero_mem

/-- Every nonzero invariant subspace attains every value at the identity. -/
theorem inducedSubspaceEvaluation_surjective [Representation.IsIrreducible ρ]
    (S : Subrepresentation (induced H ρ)) (hS : S ≠ ⊥) :
    Function.Surjective (inducedSubspaceEvaluation H ρ S) :=
  (Representation.IsIrreducible.surjective_or_eq_zero
    (k := k) (G := H) (V := V) (W := S.toSubmodule)
    (σ := S.toRepresentation.comp H.subtype) (ρ := ρ)
    (inducedSubspaceEvaluation H ρ S)).resolve_right
      (inducedSubspaceEvaluation_ne_zero H ρ S hS)

/-- No nonzero linear functional on the inducing space vanishes on the identity values
of a nonzero invariant subspace. This also applies to inner product with a nonzero vector.
-/
theorem exists_induced_value_pairing_ne_zero [Representation.IsIrreducible ρ]
    (S : Subrepresentation (induced H ρ)) (hS : S ≠ ⊥)
    (φ : Module.Dual k V) (hφ : φ ≠ 0) :
    ∃ f : S.toSubmodule, φ (f.val.val 1) ≠ 0 := by
  have hex : ∃ v, φ v ≠ 0 := by
    by_contra! he
    exact hφ (LinearMap.ext he)
  obtain ⟨v, hv⟩ := hex
  obtain ⟨f, hf⟩ := inducedSubspaceEvaluation_surjective H ρ S hS v
  exact ⟨f, by change φ (inducedSubspaceEvaluation H ρ S f) ≠ 0; rw [hf]; exact hv⟩

end FiniteGeneralLinear
