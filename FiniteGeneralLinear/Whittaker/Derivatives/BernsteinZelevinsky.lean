module

public import FiniteGeneralLinear.Whittaker.Characters.RadicalCharacters
public import FiniteGeneralLinear.FiniteGroup.Jacquet.CharacterJacquet

/-!
# Bernstein--Zelevinsky functors

The indexing follows `mirabolic n = M_(n+1)`. Thus `psiMinus` lowers the
degree by one and lands on `GL_n`, while `phiMinus` goes from `M_(n+2)` to
`M_(n+1)`. Twisted kernel invariants implement the character eigenspaces.

## References

- Carmon2023, §6.1.2
(Bernstein–Zelevinsky derivatives); Moshe2008, Chapter
6, restriction to the
  mirabolic; Math738Lectures, Theorem 6.8.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F V W : Type*} [Field F] {n : ℕ}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- `Ψ⁺`: inflate from `GL_n` to the mirabolic group of degree `n+1`. -/
abbrev psiPlus (σ : Representation ℂ (GeneralLinear n F) W) :=
  σ.comp mirabolicQuotient

/-- `Ψ⁻`: take invariants under the last-column radical. -/
abbrev psiMinus (π : Representation ℂ (mirabolic (F := F) n) V) :=
  splitJacquet mirabolicQuotient mirabolicSection π

/-- The radical-fixed space underlying the
Bernstein–Zelevinsky functor `Ψ⁻`. -/
abbrev PsiMinusSpace (π : Representation ℂ (mirabolic (F := F) n) V) :=
  Representation.invariants (π.comp mirabolicQuotient.ker.subtype)

/-- `Φ⁺`: extend by the last-column character and induce. -/
abbrev phiPlus (ψ : AddChar F ℂ) (σ : Representation ℂ (mirabolic (F := F) n) W) :=
  induced (mirabolicInertia n) (characterTwist (σ.comp inertiaQuotient) (inertiaCharacter ψ))

/-- `Φ⁻`: the last-column character eigenspace, with the smaller mirabolic action. -/
abbrev phiMinus (ψ : AddChar F ℂ) (π : Representation ℂ (mirabolic (F := F) (n + 1)) V) :=
  twistedSplitJacquet inertiaQuotient inertiaSection (inertiaCharacter ψ)
    (π.comp (mirabolicInertia n).subtype)

/-- The character eigenspace of the inertia radical underlying the
Bernstein–Zelevinsky functor
`Φ⁻`. -/
abbrev PhiMinusSpace (ψ : AddChar F ℂ)
    (π : Representation ℂ (mirabolic (F := F) (n + 1)) V) :=
  Representation.invariants
    ((characterTwist (π.comp (mirabolicInertia n).subtype) (inertiaCharacter ψ)⁻¹).comp
      inertiaQuotient.ker.subtype)

/-- `Ψ⁻ Ψ⁺` is naturally the original representation. -/
def psiMinusPlusEquiv (σ : Representation ℂ (GeneralLinear n F) W) :
    Representation.Equiv (psiMinus (psiPlus σ)) σ :=
  splitJacquetInflationEquiv mirabolicQuotient mirabolicSection mirabolicQuotient_section σ

/-- The adjunction with `Ψ⁺` on the left. -/
def psiPlusMinusAdjunction (π : Representation ℂ (mirabolic (F := F) n) V)
    (σ : Representation ℂ (GeneralLinear n F) W) :
    Representation.IntertwiningMap (psiPlus σ) π ≃ₗ[ℂ]
      Representation.IntertwiningMap σ (psiMinus π) :=
  inflationJacquetAdjunction mirabolicQuotient mirabolicSection mirabolicQuotient_section π σ

/-- The adjunction with `Ψ⁻` on the left. -/
def psiMinusPlusAdjunction [Finite F] (π : Representation ℂ (mirabolic (F := F) n) V)
    (σ : Representation ℂ (GeneralLinear n F) W) :
    Representation.IntertwiningMap π (psiPlus σ) ≃ₗ[ℂ]
      Representation.IntertwiningMap (psiMinus π) σ := by
  let := Fintype.ofFinite (mirabolicQuotient (F := F) (n := n)).ker
  exact splitJacquetAdjunction mirabolicQuotient mirabolicSection
    mirabolicQuotient_section π σ

/-- The adjunction with `Φ⁻` on the left. -/
def phiMinusPlusAdjunction [Finite F] (ψ : AddChar F ℂ)
    (π : Representation ℂ (mirabolic (F := F) (n + 1)) V)
    (σ : Representation ℂ (mirabolic (F := F) n) W) :
    Representation.IntertwiningMap π (phiPlus ψ σ) ≃ₗ[ℂ]
      Representation.IntertwiningMap (phiMinus ψ π) σ := by
  let := Fintype.ofFinite (inertiaQuotient (F := F) (n := n)).ker
  exact twistedJacquetInductionAdjunction (mirabolicInertia n) inertiaQuotient
    inertiaSection inertiaQuotient_section (inertiaCharacter ψ) π σ

/-- `Ψ⁻` on equivariant maps. -/
abbrev psiMinusMap {π : Representation ℂ (mirabolic (F := F) n) V}
    {τ : Representation ℂ (mirabolic (F := F) n) W} (A : π.IntertwiningMap τ) :=
  splitJacquetMap mirabolicQuotient mirabolicSection A

/-- `Φ⁻` on equivariant maps. -/
def phiMinusMap (ψ : AddChar F ℂ)
    {π : Representation ℂ (mirabolic (F := F) (n + 1)) V}
    {τ : Representation ℂ (mirabolic (F := F) (n + 1)) W} (A : π.IntertwiningMap τ) :
    Representation.IntertwiningMap (phiMinus ψ π) (phiMinus ψ τ) :=
  splitJacquetMap inertiaQuotient inertiaSection
    (characterTwistMap
      (Representation.IntertwiningMap.mk A.toLinearMap
        (fun g : mirabolicInertia n => A.isIntertwining' g.val)) (inertiaCharacter ψ)⁻¹)

theorem psiMinusMap_injective {π : Representation ℂ (mirabolic (F := F) n) V}
    {τ : Representation ℂ (mirabolic (F := F) n) W} (A : π.IntertwiningMap τ)
    (hA : Function.Injective A) : Function.Injective (psiMinusMap A) :=
  splitJacquetMap_injective _ _ A hA

theorem psiMinusMap_surjective [Finite F]
    {π : Representation ℂ (mirabolic (F := F) n) V}
    {τ : Representation ℂ (mirabolic (F := F) n) W} (A : π.IntertwiningMap τ)
    (hA : Function.Surjective A) : Function.Surjective (psiMinusMap A) :=
  splitJacquetMap_surjective _ _ A hA

/-- Exactness of the untwisted derivative functor. -/
theorem psiMinusMap_exact [Finite F] {U : Type*} [AddCommGroup U] [Module ℂ U]
    {π : Representation ℂ (mirabolic (F := F) n) V}
    {τ : Representation ℂ (mirabolic (F := F) n) W}
    {σ : Representation ℂ (mirabolic (F := F) n) U}
    (A : π.IntertwiningMap τ) (B : τ.IntertwiningMap σ)
    (h : LinearMap.range A.toLinearMap = LinearMap.ker B.toLinearMap) :
    LinearMap.range (psiMinusMap A).toLinearMap = LinearMap.ker (psiMinusMap B).toLinearMap :=
  splitJacquetMap_exact _ _ A B h

theorem phiMinusMap_injective (ψ : AddChar F ℂ)
    {π : Representation ℂ (mirabolic (F := F) (n + 1)) V}
    {τ : Representation ℂ (mirabolic (F := F) (n + 1)) W} (A : π.IntertwiningMap τ)
    (hA : Function.Injective A) : Function.Injective (phiMinusMap ψ A) :=
  splitJacquetMap_injective _ _ _ hA

theorem phiMinusMap_surjective [Finite F] (ψ : AddChar F ℂ)
    {π : Representation ℂ (mirabolic (F := F) (n + 1)) V}
    {τ : Representation ℂ (mirabolic (F := F) (n + 1)) W} (A : π.IntertwiningMap τ)
    (hA : Function.Surjective A) : Function.Surjective (phiMinusMap ψ A) :=
  splitJacquetMap_surjective _ _ _ hA

/-- Exactness of the character derivative functor. -/
theorem phiMinusMap_exact [Finite F] (ψ : AddChar F ℂ)
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    {π : Representation ℂ (mirabolic (F := F) (n + 1)) V}
    {τ : Representation ℂ (mirabolic (F := F) (n + 1)) W}
    {σ : Representation ℂ (mirabolic (F := F) (n + 1)) U}
    (A : π.IntertwiningMap τ) (B : τ.IntertwiningMap σ)
    (h : LinearMap.range A.toLinearMap = LinearMap.ker B.toLinearMap) :
    LinearMap.range (phiMinusMap ψ A).toLinearMap =
      LinearMap.ker (phiMinusMap ψ B).toLinearMap :=
  splitJacquetMap_exact _ _ _ _ h

end FiniteGeneralLinear.Whittaker
