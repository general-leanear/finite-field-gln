module

public import FiniteGeneralLinear.Whittaker.Derivatives.CuspidalDerivatives
public import FiniteGeneralLinear.Whittaker.Models.MultiplicityOne

/-! # Cuspidal representations are generic

## References

- Carmon2023, §4.2, Corollary 4.15 (cuspidal representations are
generic); Math738Lectures,
  Theorem 6.9; Moshe2008, Chapter 5, §5.2.
-/

@[expose] public section

noncomputable section

universe u v

namespace FiniteGeneralLinear.Whittaker

variable {F : Type u} [Field F] [Finite F]

/-- A nonzero mirabolic representation with vanishing proper-radical fixed spaces
has a nonzero Whittaker vector.
-/
theorem IsMirabolicCuspidal.whittaker_ne_bot (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) (n : ℕ) :
    ∀ {V : Type v} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
      (π : Representation ℂ (mirabolic (F := F) n) V),
      IsMirabolicCuspidal π → mirabolicVectors π ψ ≠ ⊥ := by
  induction n with
  | zero =>
    intro V _ _ _ π _
    rw [mirabolicVectors_zero]
    exact top_ne_bot
  | succ n ih =>
    intro V _ _ _ π hπ he
    let : Nontrivial (PhiMinusSpace ψ π) :=
      Submodule.nontrivial_iff_ne_bot.mpr (hπ.phiMinus_ne_bot ψ hψ)
    have hsmall := ih (Whittaker.phiMinus ψ π) (hπ.phiMinus ψ)
    let : Subsingleton (mirabolicVectors π ψ) := Submodule.subsingleton_iff_eq_bot.mpr he
    apply hsmall
    apply Submodule.subsingleton_iff_eq_bot.mp
    exact (phiMinusWhittakerEquiv ψ π).injective.subsingleton

variable {V : Type v} [AddCommGroup V] [Module ℂ V] {n : ℕ}

omit [Finite F] in
/-- Restriction to the mirabolic subgroup leaves the Whittaker vector space unchanged. -/
@[simp] theorem mirabolicVectors_restriction
    (π : Representation ℂ (GeneralLinear (n + 1) F) V) (ψ : AddChar F ℂ) :
    mirabolicVectors (π.comp (mirabolic n).subtype) ψ = vectors π ψ := rfl

/-- Every nonzero cuspidal representation is generic, including reducible ones. -/
theorem isGeneric_of_isCuspidal [Nontrivial V]
    (π : Representation ℂ (GeneralLinear (n + 1) F) V) (hπ : IsCuspidal π)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) : IsGeneric π ψ :=
  (isMirabolicCuspidal_restriction π hπ).whittaker_ne_bot ψ hψ n _

/-- An irreducible cuspidal representation has a unique Whittaker line. -/
theorem irreducible_cuspidal_whittakerType [Module.Finite ℂ V]
    (π : Representation ℂ (GeneralLinear (n + 1) F) V) [Representation.IsIrreducible π]
    (hπ : IsCuspidal π) (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) : IsWhittakerType π ψ := by
  let := irreducible_nontrivial π
  exact irreducible_generic_whittakerType π ψ hψ (isGeneric_of_isCuspidal π hπ ψ hψ)

end FiniteGeneralLinear.Whittaker
