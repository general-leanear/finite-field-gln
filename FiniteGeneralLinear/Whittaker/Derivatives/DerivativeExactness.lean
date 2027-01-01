module

public import FiniteGeneralLinear.Whittaker.Derivatives.BernsteinZelevinsky
public import FiniteGeneralLinear.FiniteGroup.Induction.InductionExactness

/-! # Exactness of the positive Bernstein--Zelevinsky
functors

## References

- Carmon2023, §6.1.2; Math738Lectures,
Bernstein–Zelevinsky derivative construction and
Theorem
  6.8; Moshe2008, Chapter 6.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F V W U : Type*} [Field F] {n : ℕ}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]

/-- Inflation on equivariant maps. -/
def psiPlusMap {π : Representation ℂ (GeneralLinear n F) V}
    {τ : Representation ℂ (GeneralLinear n F) W} (A : π.IntertwiningMap τ) :
    Representation.IntertwiningMap (psiPlus π) (psiPlus τ) :=
  ⟨A.toLinearMap, fun g => A.isIntertwining' (mirabolicQuotient g)⟩

/-- Character induction on equivariant maps. -/
def phiPlusMap (ψ : AddChar F ℂ) {π : Representation ℂ (mirabolic (F := F) n) V}
    {τ : Representation ℂ (mirabolic (F := F) n) W} (A : π.IntertwiningMap τ) :
    Representation.IntertwiningMap (phiPlus ψ π) (phiPlus ψ τ) :=
  Representation.coindMap (mirabolicInertia n).subtype
    (characterTwistMap
      (Representation.IntertwiningMap.mk A.toLinearMap
        (fun g => A.isIntertwining' (inertiaQuotient g))) (inertiaCharacter ψ))

theorem psiPlusMap_injective {π : Representation ℂ (GeneralLinear n F) V}
    {τ : Representation ℂ (GeneralLinear n F) W} (A : π.IntertwiningMap τ)
    (hA : Function.Injective A) : Function.Injective (psiPlusMap A) := hA

theorem psiPlusMap_surjective {π : Representation ℂ (GeneralLinear n F) V}
    {τ : Representation ℂ (GeneralLinear n F) W} (A : π.IntertwiningMap τ)
    (hA : Function.Surjective A) : Function.Surjective (psiPlusMap A) := hA

theorem psiPlusMap_exact {π : Representation ℂ (GeneralLinear n F) V}
    {τ : Representation ℂ (GeneralLinear n F) W}
    {σ : Representation ℂ (GeneralLinear n F) U}
    (A : π.IntertwiningMap τ) (B : τ.IntertwiningMap σ)
    (h : LinearMap.range A.toLinearMap = LinearMap.ker B.toLinearMap) :
    LinearMap.range (psiPlusMap A).toLinearMap = LinearMap.ker (psiPlusMap B).toLinearMap := h

theorem phiPlusMap_injective (ψ : AddChar F ℂ)
    {π : Representation ℂ (mirabolic (F := F) n) V}
    {τ : Representation ℂ (mirabolic (F := F) n) W} (A : π.IntertwiningMap τ)
    (hA : Function.Injective A) : Function.Injective (phiPlusMap ψ A) :=
  inducedMap_injective _ _ hA

theorem phiPlusMap_surjective (ψ : AddChar F ℂ)
    {π : Representation ℂ (mirabolic (F := F) n) V}
    {τ : Representation ℂ (mirabolic (F := F) n) W} (A : π.IntertwiningMap τ)
    (hA : Function.Surjective A) : Function.Surjective (phiPlusMap ψ A) :=
  inducedMap_surjective _ _ hA

theorem phiPlusMap_exact (ψ : AddChar F ℂ)
    {π : Representation ℂ (mirabolic (F := F) n) V}
    {τ : Representation ℂ (mirabolic (F := F) n) W}
    {σ : Representation ℂ (mirabolic (F := F) n) U}
    (A : π.IntertwiningMap τ) (B : τ.IntertwiningMap σ)
    (h : LinearMap.range A.toLinearMap = LinearMap.ker B.toLinearMap) :
    LinearMap.range (phiPlusMap ψ A).toLinearMap = LinearMap.ker (phiPlusMap ψ B).toLinearMap :=
  inducedMap_exact _ _ _ h

end FiniteGeneralLinear.Whittaker
