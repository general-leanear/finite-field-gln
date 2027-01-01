module

public import FiniteGeneralLinear.Core.GeneralLinearCardinality
public import FiniteGeneralLinear.Whittaker.Derivatives.CuspidalRestriction
public import FiniteGeneralLinear.Whittaker.Derivatives.Cardinality
public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterRestriction
public import FiniteGeneralLinear.Whittaker.Classification.GenericConstituents

/-!
# The mirabolic dimension bound

This is the dimension obstruction used by SilbergerZink2000,
Corollary
5.7, and Carmon2023, Theorem 5.28 (Section 5.3). The argument is
independent
of Green and Macdonald character formulas.
A generic representation has a nonzero
map onto the irreducible mirabolic Gelfand--Graev representation.
The irreducibility input comes from the mirabolic theory in this library; compare
SilbergerZink2000,
Lemma 5.3, and Carmon2023, Proposition 4.20, which credit S. I.
Gelfand.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module ℂ V]
  [Module.Finite ℂ V] {n : ℕ}

/-- A generic representation has dimension at least the mirabolic Gelfand--Graev degree. -/
theorem generic_finrank_ge_mirabolic
    (π : Representation ℂ (GeneralLinear (n + 1) F) V)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) (hπ : IsGeneric π ψ) :
    Module.finrank ℂ (InducedSpace (mirabolicUnipotent (F := F) (n := n))
      (characterRepresentation (mirabolicCharacter ψ))) ≤ Module.finrank ℂ V := by
  classical
  let R : Representation ℂ (mirabolic (F := F) n) V := π.comp (mirabolic n).subtype
  let C := Representation.coind (unipotentToMirabolic (F := F) (n := n))
    (characterRepresentation (character ψ))
  let e := mirabolicCoindEquiv (n := n) ψ
  let : Representation.IsIrreducible C :=
    (irreducible_equiv_iff e).mpr (mirabolicGelfandGraev_irreducible ψ hψ)
  have hd : Module.finrank ℂ (R.IntertwiningMap C) ≠ 0 := by
    rw [finrank_characterSpace_coind_hom]
    exact (Whittaker.isGeneric_iff_finrank_ne_zero π ψ).mp hπ
  obtain ⟨A, hA⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)
    (M := Representation.IntertwiningMap R C)).mp (Nat.pos_of_ne_zero hd)
  have hs := (Representation.IsIrreducible.surjective_or_eq_zero (ρ := C) (σ := R) A).resolve_right
    hA
  have hle := LinearMap.finrank_le_finrank_of_surjective (f := A.toLinearMap) hs
  rw [e.toLinearEquiv.finrank_eq] at hle
  exact hle

/-- The explicit numerical form of the generic dimension obstruction. -/
theorem generic_finrank_lower_bound
    (π : Representation ℂ (GeneralLinear (n + 1) F) V)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) (hπ : IsGeneric π ψ) :
    Nat.card (GeneralLinear n F) * Nat.card F ^ n / Nat.card F ^ (n + 1).choose 2 ≤
      Module.finrank ℂ V := by
  simpa only [finrank_mirabolicGelfandGraev] using
    generic_finrank_ge_mirabolic π ψ hψ hπ

/-- Clearing the unipotent group order gives an integral dimension bound. -/
theorem generic_finrank_weighted_bound
    (π : Representation ℂ (GeneralLinear (n + 1) F) V)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) (hπ : IsGeneric π ψ) :
    Nat.card (GeneralLinear n F) * Nat.card F ^ n ≤
      Module.finrank ℂ V * Nat.card F ^ (n + 1).choose 2 := by
  classical
  let U := mirabolicUnipotent (F := F) (n := n)
  let D := Module.finrank ℂ
    (InducedSpace U (characterRepresentation (mirabolicCharacter ψ)))
  have hd : D = U.index := by
    dsimp only [D]
    rw [finrank_induced, Module.finrank_self, mul_one]
  have hcard : Nat.card U = Nat.card F ^ (n + 1).choose 2 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (upperUnipotent_le_mirabolic (F := F) (n := n))).toEquiv, card_upperUnipotent]
  have he : D * Nat.card F ^ (n + 1).choose 2 =
      Nat.card (GeneralLinear n F) * Nat.card F ^ n := by
    rw [← hcard, hd, Subgroup.index_mul_card, card_mirabolic]
  rw [← he]
  exact Nat.mul_le_mul_right _ (generic_finrank_ge_mirabolic π ψ hψ hπ)

/-- A generic representation has the mirabolic degree bound in ambient-rank form. -/
theorem generic_finrank_card_bound
    (π : Representation ℂ (GeneralLinear n F) V) (hn : 0 < n)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) (hπ : IsGeneric π ψ) :
    Nat.card (GeneralLinear n F) ≤
      Module.finrank ℂ V * Nat.card F ^ n.choose 2 * (Nat.card F ^ n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have h := generic_finrank_weighted_bound π ψ hψ hπ
  calc
    _ = (Nat.card F ^ (m + 1) - 1) *
        (Nat.card (GeneralLinear m F) * Nat.card F ^ m) := by
      rw [card_generalLinear_succ]; ring
    _ ≤ (Nat.card F ^ (m + 1) - 1) *
        (Module.finrank ℂ V * Nat.card F ^ (m + 1).choose 2) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

end FiniteGeneralLinear.Whittaker
