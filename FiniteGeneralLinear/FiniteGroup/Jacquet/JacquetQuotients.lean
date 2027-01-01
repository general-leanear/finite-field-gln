module

public import FiniteGeneralLinear.FiniteGroup.Jacquet.JacquetAdjunction

/-!
# Jacquet restriction through a surjective quotient

A surjective map compatible with the Levi projections identifies the two
kernel-fixed spaces. Compatible sections identify their Levi actions as well.
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {k P Q L V : Type*} [Field k] [Group P] [Group Q] [Group L]
  [AddCommGroup V] [Module k V]

/-- Compatible surjective quotients give the same kernel-fixed subspace.

Reference: Related Jacquet quotient and parabolic induction:
Carmon2023, Theorem 3.15, and §3.17.
-/
theorem invariants_quotient_eq (θ : Q →* P) (hθ : Function.Surjective θ)
    (φ : P →* L) (ψ : Q →* L) (hφ : ∀ q, φ (θ q) = ψ q)
    (ρ : Representation k P V) :
    Representation.invariants ((ρ.comp θ).comp ψ.ker.subtype) =
      Representation.invariants (ρ.comp φ.ker.subtype) := by
  ext v
  constructor
  · intro hv p
    obtain ⟨q, hq⟩ := hθ p.val
    have hψ : ψ q = 1 := by rw [← hφ, hq]; exact p.property
    have h := hv (⟨q, hψ⟩ : ψ.ker)
    change ρ (θ q) v = v at h
    change ρ p.val v = v
    rwa [hq] at h
  · intro hv q
    have hp : φ (θ q.val) = 1 := (hφ q.val).trans q.property
    exact hv (⟨θ q.val, hp⟩ : φ.ker)

/-- Jacquet representations agree after pulling back through a compatible
surjective quotient; the equivalence is the identity on ambient vectors. -/
noncomputable def splitJacquetQuotientEquiv (θ : Q →* P) (hθ : Function.Surjective θ)
    (φ : P →* L) (ψ : Q →* L) (hφ : ∀ q, φ (θ q) = ψ q)
    (s : L →* P) (t : L →* Q) (hs : ∀ l, θ (t l) = s l)
    (ρ : Representation k P V) :
    Representation.Equiv (splitJacquet ψ t (ρ.comp θ)) (splitJacquet φ s ρ) :=
  Representation.Equiv.mk (LinearEquiv.ofEq _ _ (invariants_quotient_eq θ hθ φ ψ hφ ρ)) (by
    intro l
    ext v
    change ρ (θ (t l)) v.val = ρ (s l) v.val
    rw [hs])

/-- Relabeling the Levi quotient pulls back the Jacquet representation along
the same isomorphism. -/
noncomputable def splitJacquetRelabelEquiv {K : Type*} [Group K]
    (φ : P →* L) (s : L →* P) (e : K ≃* L) (ρ : Representation k P V) :
    Representation.Equiv
      (splitJacquet (e.symm.toMonoidHom.comp φ) (s.comp e.toMonoidHom) ρ)
      ((splitJacquet φ s ρ).comp e.toMonoidHom) := by
  have hker : (e.symm.toMonoidHom.comp φ).ker = φ.ker := by
    ext p
    change e.symm (φ p) = 1 ↔ φ p = 1
    exact e.symm.map_eq_one_iff
  have hJ : Representation.invariants (ρ.comp (e.symm.toMonoidHom.comp φ).ker.subtype) =
      Representation.invariants (ρ.comp φ.ker.subtype) := by rw [hker]
  exact Representation.Equiv.mk (LinearEquiv.ofEq _ _ hJ) (by intro l; ext v; rfl)

end FiniteGeneralLinear
