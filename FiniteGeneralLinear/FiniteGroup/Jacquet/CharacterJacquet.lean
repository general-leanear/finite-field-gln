module

public import FiniteGeneralLinear.FiniteGroup.Jacquet.SplitJacquet
public import FiniteGeneralLinear.FiniteGroup.Induction.CoinductionReciprocity

/-! # Twisted Jacquet adjunction for a split quotient -/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Move a character twist from the target to the inverse twist on the source. -/
def characterTwistHomEquiv (ρ : Representation k G V) (σ : Representation k G W)
    (χ : Character k G) :
    ρ.IntertwiningMap (characterTwist σ χ) ≃ₗ[k]
      (characterTwist ρ χ⁻¹).IntertwiningMap σ where
  toFun A := {
    toLinearMap := A.toLinearMap
    isIntertwining' g := by
      ext v
      simp only [LinearMap.comp_apply, characterTwist_apply, MonoidHom.inv_apply,
        Units.val_inv_eq_inv_val, Representation.IntertwiningMap.toLinearMap_apply]
      rw [map_smul, A.isIntertwining]
      simp [smul_smul] }
  invFun A := {
    toLinearMap := A.toLinearMap
    isIntertwining' g := by
      ext v
      change A (ρ g v) = (χ g : k) • σ g (A v)
      have he := congrArg (fun w => (χ g : k) • w)
        (Representation.IntertwiningMap.isIntertwining _ _ A g v)
      simpa [characterTwist_apply, map_smul, smul_smul] using he }
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {P L : Type*} [Group P] [Group L]

/-- Twist by the inverse extension and take kernel invariants. -/
abbrev twistedSplitJacquet (p : P →* L) (s : L →* P) (χ : Character k P)
    (ρ : Representation k P V) :
    Representation k L
      (Representation.invariants ((characterTwist ρ χ⁻¹).comp p.ker.subtype)) :=
  splitJacquet p s (characterTwist ρ χ⁻¹)

/-- On twisted kernel invariants, the ambient action is the inflated quotient
action multiplied by the character.

Reference: Related Jacquet-character construction: Carmon2023, §3.17
(cuspidality via proper
Jacquet spaces) and Theorem 3.15 (parabolic Mackey formula).
-/
theorem twistedSplitJacquet_action (p : P →* L) (s : L →* P)
    (hs : ∀ l, p (s l) = l) (χ : Character k P) (ρ : Representation k P V) (g : P)
    (v : Representation.invariants ((characterTwist ρ χ⁻¹).comp p.ker.subtype)) :
    ρ g v.val = (χ g : k) • (twistedSplitJacquet p s χ ρ (p g) v).val := by
  have he := splitJacquet_action p s hs (characterTwist ρ χ⁻¹) g v
  change ((χ g)⁻¹ : kˣ).val • ρ g v.val = _ at he
  rw [Units.val_inv_eq_inv_val] at he
  have hh := congrArg (fun w => (χ g : k) • w) he
  rwa [smul_smul, mul_inv_cancel₀ (χ g).ne_zero, one_smul] at hh

/-- Frobenius reciprocity followed by twisted Jacquet adjunction. -/
def twistedJacquetInductionAdjunction [CharZero k]
    (H : Subgroup G) (p : H →* L) (s : L →* H) (hs : ∀ l, p (s l) = l)
    [Fintype p.ker] (χ : Character k H)
    (ρ : Representation k G V) (σ : Representation k L W) :
    ρ.IntertwiningMap (induced H (characterTwist (σ.comp p) χ)) ≃ₗ[k]
      Representation.IntertwiningMap
        (twistedSplitJacquet p s χ (ρ.comp H.subtype)) σ :=
  (coindHomEquiv H.subtype ρ _).trans
    ((characterTwistHomEquiv (ρ.comp H.subtype) (σ.comp p) χ).trans
      (splitJacquetAdjunction p s hs (characterTwist (ρ.comp H.subtype) χ⁻¹) σ))

end FiniteGeneralLinear
