module

public import FiniteGeneralLinear.Whittaker.Models.MirabolicSupport
public import FiniteGeneralLinear.FiniteGroup.Bessel.BiCharacterSupport

/-! # The irreducible Whittaker representation of the mirabolic subgroup -/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F : Type*} [Field F] {n : ℕ}

/-- The full upper unipotent subgroup, regarded as a subgroup of the mirabolic group. -/
abbrev mirabolicUnipotent : Subgroup (mirabolic (F := F) n) :=
  (upperUnipotent (n + 1)).subgroupOf (mirabolic n)

/-- The ordinary Whittaker character restricted to the unipotent subgroup inside the mirabolic
group. -/
def mirabolicCharacter (ψ : AddChar F ℂ) : Character ℂ (mirabolicUnipotent (F := F) (n := n)) :=
  (character ψ).comp (Subgroup.subgroupOfEquivOfLe upperUnipotent_le_mirabolic).toMonoidHom

/-- Induction of the nondegenerate character to the mirabolic subgroup. -/
abbrev mirabolicGelfandGraev (ψ : AddChar F ℂ) :=
  induced (mirabolicUnipotent (n := n)) (characterRepresentation (mirabolicCharacter ψ))

/-- The mirabolic Gelfand--Graev representation is irreducible.

Reference: Carmon2023, Proposition 4.20 (cuspidal restriction to the
mirabolic); Math738Lectures,
Lemma 6.3; Moshe2008, Chapter 6.
-/
theorem mirabolicGelfandGraev_irreducible [Finite F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) :
    Representation.IsIrreducible (mirabolicGelfandGraev (n := n) ψ) := by
  apply induced_irreducible_of_bi_support
  intro f hf g hg
  have he := IsBiCharacter.extendZero upperUnipotent_le_mirabolic (character ψ) f hf
  exact biCharacter_mirabolic_support ψ hψ _ he g.val g.property
    (by simpa only [subgroupExtendZero_apply] using hg)

end FiniteGeneralLinear.Whittaker
