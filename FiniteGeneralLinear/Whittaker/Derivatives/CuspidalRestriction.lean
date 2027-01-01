module

public import FiniteGeneralLinear.Whittaker.Classification.CuspidalGeneric
public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterModel

/-! # The mirabolic restriction and dimension of an irreducible cuspidal representation

## References

- Related cuspidal restriction to the mirabolic: Carmon2023,
Proposition 4.20; Math738Lectures,
  §“Bernstein–Zelevinsky derivatives,” Theorem 6.9;
  Moshe2008, Chapter 5, §5.3.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F V : Type*} [Field F] {n : ℕ} [AddCommGroup V] [Module ℂ V]

/-- The two ways of presenting induction from the mirabolic upper unipotent group. -/
def mirabolicCoindEquiv (ψ : AddChar F ℂ) :
    (Representation.coind (unipotentToMirabolic (F := F) (n := n))
      (characterRepresentation (character ψ))).Equiv (mirabolicGelfandGraev ψ) :=
  coindDomainEquiv (Subgroup.subgroupOfEquivOfLe upperUnipotent_le_mirabolic)
    unipotentToMirabolic (characterRepresentation (character ψ))

theorem IsMirabolicCuspidal.subrepresentation
    {π : Representation ℂ (mirabolic (F := F) n) V} (hπ : IsMirabolicCuspidal π)
    (S : Subrepresentation π) : IsMirabolicCuspidal S.toRepresentation := by
  intro a ha₀ ha v hv
  apply Subtype.ext
  apply hπ a ha₀ ha v.val
  intro g hg
  exact congrArg Subtype.val (hv g hg)

/-- A cuspidal mirabolic representation with one Whittaker line is the
Gelfand--Graev representation. -/
def mirabolicCuspidalEquivGelfandGraev [Finite F] [Nontrivial V]
    (π : Representation ℂ (mirabolic (F := F) n) V) (hπ : IsMirabolicCuspidal π)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (hdim : Module.finrank ℂ (mirabolicVectors π ψ) = 1) :
    π.Equiv (mirabolicGelfandGraev (n := n) ψ) := by
  let := Fintype.ofFinite (upperUnipotent (F := F) (n + 1))
  let e := mirabolicCoindEquiv (n := n) ψ
  let : Representation.IsIrreducible
      (Representation.coind (unipotentToMirabolic (F := F) (n := n))
        (characterRepresentation (character ψ))) :=
    (irreducible_equiv_iff e).mpr (mirabolicGelfandGraev_irreducible ψ hψ)
  let ℓ := (Module.nonempty_linearEquiv_of_finrank_eq_one hdim).some.symm
  refine (characterModelEquiv unipotentToMirabolic π (character ψ) ℓ ?_).trans e
  intro S hS
  have hn : S.toSubmodule ≠ ⊥ := by
    intro he
    apply hS
    apply SetLike.ext
    intro v
    change v ∈ S.toSubmodule ↔ v ∈ (⊥ : Submodule ℂ V)
    rw [he]
  let : Nontrivial S.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr hn
  exact (hπ.subrepresentation S).whittaker_ne_bot ψ hψ n S.toRepresentation

/-- Restricting an irreducible cuspidal representation to the mirabolic subgroup
gives induction of the nondegenerate unipotent character. -/
def cuspidalMirabolicEquiv [Finite F] [Module.Finite ℂ V]
    (π : Representation ℂ (GeneralLinear (n + 1) F) V) [Representation.IsIrreducible π]
    (hπ : IsCuspidal π) (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) :
    Representation.Equiv (π.comp (mirabolic n).subtype) (mirabolicGelfandGraev ψ) := by
  let := irreducible_nontrivial π
  exact mirabolicCuspidalEquivGelfandGraev (π.comp (mirabolic n).subtype)
    (isMirabolicCuspidal_restriction π hπ) ψ hψ
    (irreducible_cuspidal_whittakerType π hπ ψ hψ)

theorem cuspidal_mirabolic_irreducible [Finite F] [Module.Finite ℂ V]
    (π : Representation ℂ (GeneralLinear (n + 1) F) V) [Representation.IsIrreducible π]
    (hπ : IsCuspidal π) (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) :
    Representation.IsIrreducible (π.comp (mirabolic n).subtype) :=
  (irreducible_equiv_iff (cuspidalMirabolicEquiv π hπ ψ hψ)).mpr
    (mirabolicGelfandGraev_irreducible ψ hψ)

/-- The dimension formula for irreducible cuspidal representations. -/
theorem finrank_cuspidal [Finite F] [Module.Finite ℂ V]
    (π : Representation ℂ (GeneralLinear (n + 1) F) V) [Representation.IsIrreducible π]
    (hπ : IsCuspidal π) (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) :
    Module.finrank ℂ V =
      Nat.card (GeneralLinear n F) * Nat.card F ^ n / Nat.card F ^ (n + 1).choose 2 := by
  rw [(cuspidalMirabolicEquiv π hπ ψ hψ).toLinearEquiv.finrank_eq]
  exact finrank_mirabolicGelfandGraev ψ

end FiniteGeneralLinear.Whittaker
