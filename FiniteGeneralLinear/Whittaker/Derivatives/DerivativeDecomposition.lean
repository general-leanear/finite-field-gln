module

public import FiniteGeneralLinear.Whittaker.Derivatives.DerivativeIdentities

/-!
# Iterated derivatives and reconstruction

`derivative ψ n π k` is the `(k+1)`-st derivative of a representation of
`M_(n+1)`, and is a representation of `GL_(n-k)`.

`derivativeDecomposition` writes the complete derivative expansion recursively:
the first term is `Ψ⁺ Ψ⁻ π`, and all subsequent terms are the expansion of
`Φ⁻ π` lifted by `Φ⁺`. Products denote direct sums. Since induction commutes
with products, this is the nested form of the sum of `(Φ⁺)^k Ψ⁺ π^(k+1)`.
-/

@[expose] public section

noncomputable section

universe u v

namespace FiniteGeneralLinear.Whittaker

variable {F : Type u} [Field F]

/-- Bundled mirabolic representations, in a universe closed under induction. -/
abbrev MirabolicRep (F : Type u) [Field F] (n : ℕ) :=
  Rep.{max u v} ℂ (mirabolic (F := F) n)

/-- Bundled `Ψ⁻`. -/
def psiMinusRep {n : ℕ} (π : MirabolicRep.{u, v} F n) :
    Rep.{max u v} ℂ (GeneralLinear n F) := Rep.of (psiMinus π.ρ)

/-- Bundled `Ψ⁺`. -/
def psiPlusRep {n : ℕ} (σ : Rep.{max u v} ℂ (GeneralLinear n F)) :
    MirabolicRep.{u, v} F n := Rep.of (psiPlus σ.ρ)

/-- Bundled `Φ⁻`. -/
def phiMinusRep (ψ : AddChar F ℂ) {n : ℕ} (π : MirabolicRep.{u, v} F (n + 1)) :
    MirabolicRep.{u, v} F n := Rep.of (phiMinus ψ π.ρ)

/-- Bundled `Φ⁺`. -/
def phiPlusRep (ψ : AddChar F ℂ) {n : ℕ} (π : MirabolicRep.{u, v} F n) :
    MirabolicRep.{u, v} F (n + 1) := Rep.of (phiPlus ψ π.ρ)

/-- The direct sum of two bundled mirabolic representations. -/
def mirabolicRepProd {n : ℕ} (π τ : MirabolicRep.{u, v} F n) :
    MirabolicRep.{u, v} F n := Rep.of (π.ρ.prod τ.ρ)

/-- Character induction transports an equivalence of representations. -/
def phiPlusRepEquiv (ψ : AddChar F ℂ) {n : ℕ} {π τ : MirabolicRep.{u, v} F n}
    (e : π.ρ.Equiv τ.ρ) : (phiPlusRep ψ π).ρ.Equiv (phiPlusRep ψ τ).ρ :=
  coindEquiv (mirabolicInertia n).subtype
    (characterTwistEquiv (representationCompEquiv inertiaQuotient e) (inertiaCharacter ψ))

/-- The `(k+1)`-st Bernstein--Zelevinsky derivative. -/
def derivative (ψ : AddChar F ℂ) : (n : ℕ) → MirabolicRep.{u, v} F n →
    (k : Fin (n + 1)) → Rep.{max u v} ℂ (GeneralLinear (n - k.val) F)
  | 0, π, k => Fin.cases (psiMinusRep π) (fun i => Fin.elim0 i) k
  | n + 1, π, k => Fin.cases (psiMinusRep π)
      (fun j => by
        rw [show n + 1 - j.succ.val = n - j.val by simp only [Fin.val_succ]; omega]
        exact derivative ψ n (phiMinusRep ψ π) j) k

/-- The complete derivative expansion, as a recursive direct sum. -/
def derivativeDecomposition (ψ : AddChar F ℂ) :
    (n : ℕ) → MirabolicRep.{u, v} F n → MirabolicRep.{u, v} F n
  | 0, π => psiPlusRep (psiMinusRep π)
  | n + 1, π => mirabolicRepProd
      (phiPlusRep ψ (derivativeDecomposition ψ n (phiMinusRep ψ π)))
      (psiPlusRep (psiMinusRep π))

/-- Lift a decomposition of the character derivative through the fundamental splitting. -/
def derivativeDecompositionStepEquiv [Finite F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    {n : ℕ} (π : MirabolicRep.{u, v} F (n + 1)) (τ : MirabolicRep.{u, v} F n)
    (e : (phiMinusRep ψ π).ρ.Equiv τ.ρ) :
    π.ρ.Equiv (mirabolicRepProd (phiPlusRep ψ τ) (psiPlusRep (psiMinusRep π))).ρ :=
  (bernsteinZelevinskySplitting ψ hψ π.ρ).trans
    (representationProdEquiv (phiPlusRepEquiv ψ e)
      (Representation.Equiv.refl (psiPlus (psiMinus π.ρ))))

/-- Every mirabolic representation is reconstructed from all its derivatives. -/
def derivativeDecompositionEquiv [Finite F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) :
    (n : ℕ) → (π : MirabolicRep.{u, v} F n) →
      π.ρ.Equiv (derivativeDecomposition ψ n π).ρ
  | 0, π => bernsteinZelevinskyBase π.ρ
  | n + 1, π => derivativeDecompositionStepEquiv ψ hψ π
      (derivativeDecomposition ψ n (phiMinusRep ψ π))
      (derivativeDecompositionEquiv ψ hψ n (phiMinusRep ψ π))

end FiniteGeneralLinear.Whittaker
