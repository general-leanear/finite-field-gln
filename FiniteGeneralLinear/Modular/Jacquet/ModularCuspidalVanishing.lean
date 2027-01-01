module

public import FiniteGeneralLinear.Modular.Jacquet.ModularParabolicAdjunction
public import FiniteGeneralLinear.ParabolicInduction.Blocks.BlockNormalization

/-!
# Cuspidal vanishing in nondefining characteristic

A cuspidal representation has no maps into induction from a block parabolic
with at least two nonempty blocks. Only the order of the unipotent radical
must be invertible; the ambient general linear group need not have invertible
order in the coefficient field. This is the vanishing used in the matching
argument for cuspidal support.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.BlockDecomposition

variable {F k V W : Type*} [Field F] [Finite F] [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {n : ℕ}

/-- A cuspidal representation has no intertwiner into an induction from a
block decomposition with at least two nonempty blocks, in nondefining
characteristic. -/
theorem intertwiner_induction_eq_zero_of_isCuspidal (D : BlockDecomposition n)
    (hq : (Nat.card F : k) ≠ 0) (ρ : Representation k (GeneralLinear n F) V)
    (hρ : IsCuspidal ρ) (hD : 1 < D.active.card)
    (σ : Representation k (D.Levi (F := F)) W)
    (A : ρ.IntertwiningMap (D.induction σ)) : A = 0 := by
  let e := D.modularAdjunction hq ρ σ
  apply e.injective
  rw [map_zero]
  let : Subsingleton (Representation.invariants
      ((ρ.comp D.parabolic.subtype).comp D.projection.ker.subtype)) :=
    Submodule.subsingleton_iff_eq_bot.mpr (D.invariants_eq_bot_of_isCuspidal ρ hρ hD)
  apply Representation.IntertwiningMap.ext
  ext v
  have hv : v = 0 := Subsingleton.elim _ _
  simp [hv]

end FiniteGeneralLinear.BlockDecomposition
