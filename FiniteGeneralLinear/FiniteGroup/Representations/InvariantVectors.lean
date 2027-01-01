module

public import Mathlib.RepresentationTheory.Irreducible

/-!
# Fixed vectors in irreducible representations
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- An irreducible representation with a nonzero fixed vector has trivial action.

Reference: Related invariant vectors and averaging: Carmon2023,
§2.1, Definition 2.1
(trivial-character Jacquet space) and Theorem 2.5 (Frobenius reciprocity).
-/
theorem fixed_vector_eq_zero_of_irreducible_nontrivial (ρ : Representation k G V)
    [Representation.IsIrreducible ρ] (hρ : ρ ≠ Representation.trivial k G V)
    (v : V) (hv : ∀ g, ρ g v = v) : v = 0 := by
  let A : (Representation.trivial k G k).IntertwiningMap ρ :=
    { toLinearMap := (LinearMap.id : k →ₗ[k] k).smulRight v
      isIntertwining' g := by
        apply LinearMap.ext
        intro c
        change c • v = ρ g (c • v)
        simp [hv] }
  rcases Representation.IsIrreducible.surjective_or_eq_zero A with hA | hA
  · exfalso
    apply hρ
    ext g w
    obtain ⟨c, rfl⟩ := hA w
    change ρ g (c • v) = c • v
    simp [hv]
  · have he := congrArg (fun B : (Representation.trivial k G k).IntertwiningMap ρ => B 1) hA
    simpa [A] using he

end FiniteGeneralLinear
