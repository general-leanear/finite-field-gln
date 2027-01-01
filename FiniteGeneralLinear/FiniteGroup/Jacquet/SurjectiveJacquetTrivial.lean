module

public import FiniteGeneralLinear.FiniteGroup.Jacquet.SurjectiveJacquet

/-!
# Jacquet restriction when the kernel acts trivially

If a quotient kernel already acts trivially, its fixed space is the whole
representation. Inflating the quotient Jacquet action therefore recovers
the original representation. The equivalence is the inclusion of fixed
vectors and requires neither averaging nor a section of the quotient.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k P L V : Type*} [Field k] [Group P] [Group L]
  [AddCommGroup V] [Module k V]

/-- For a representation trivial on the kernel, inclusion of fixed vectors
identifies the inflated quotient Jacquet action with the original action. -/
def surjectiveJacquetInflationEquivOfTrivialKernel
    (φ : P →* L) (hφ : Function.Surjective φ) (ρ : Representation k P V)
    (hρ : ∀ u : φ.ker, ρ u.val = 1) :
    Representation.Equiv ((surjectiveJacquet φ hφ ρ).comp φ) ρ := by
  let : Representation.IsTrivial (ρ.comp φ.ker.subtype) := ⟨fun u => hρ u⟩
  refine Representation.Equiv.mk
    (LinearEquiv.ofTop _ (Representation.invariants_eq_top (ρ.comp φ.ker.subtype))) ?_
  intro p
  apply LinearMap.ext
  intro v
  exact surjectiveJacquet_action φ hφ ρ p v

end FiniteGeneralLinear
