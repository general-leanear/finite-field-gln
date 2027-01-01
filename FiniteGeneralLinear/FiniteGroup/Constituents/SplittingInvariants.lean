module

public import FiniteGeneralLinear.FiniteGroup.Representations.RepresentationEquivalences

/-! # Fixed vectors under an equivariant direct-sum decomposition

## References

- Related invariant-subspace splitting: Carmon2023, §2.1, Definition
2.1 (trivial-character
  Jacquet space) and Theorem 2.5 (Frobenius reciprocity).
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {k G V W U : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup U] [Module k U]

/-- An element acting trivially on both factors of an equivariant direct-sum decomposition acts
trivially on the original representation. -/
theorem fixed_of_equiv_prod (ρ : Representation k G V) (σ : Representation k G W)
    (τ : Representation k G U) (e : Representation.Equiv ρ (σ.prod τ)) (g : G)
    (hσ : ∀ w, σ g w = w) (hτ : ∀ u, τ g u = u) (v : V) : ρ g v = v := by
  apply e.toLinearEquiv.injective
  exact (LinearMap.congr_fun (e.isIntertwining' g) v).trans
    (Prod.ext (hσ (e v).1) (hτ (e v).2))

end FiniteGeneralLinear
