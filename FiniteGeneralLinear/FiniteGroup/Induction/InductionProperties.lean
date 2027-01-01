module

public import FiniteGeneralLinear.FiniteGroup.Representations.EquivalencePullback
public import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Direct sums and transitivity of induction

Explicit intertwining equivalences used in Propositions 3.2 and 3.3.
Binary direct sums are represented by products of vector spaces.
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {k H K G V W : Type*} [CommRing k] [Group H] [Group K] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Tensor products distribute over binary direct sums as representations. -/
noncomputable def tensorProductDirectSum {U : Type*} [AddCommGroup U] [Module k U]
    (ρ : Representation k H V) (σ : Representation k H W) (τ : Representation k H U) :
    (ρ.tprod (σ.prod τ)).Equiv ((ρ.tprod σ).prod (ρ.tprod τ)) :=
  Representation.Equiv.mk (TensorProduct.prodRight k k V W U)
    (by intro g; ext v w <;> rfl)

/-- Induction commutes with binary direct sums. -/
noncomputable def coindProduct (φ : H →* G)
    (ρ : Representation k H V) (σ : Representation k H W) :
    (Representation.coind φ (ρ.prod σ)).Equiv
      ((Representation.coind φ ρ).prod (Representation.coind φ σ)) :=
  Representation.Equiv.mk
    { toFun := fun f =>
        (⟨fun g => (f.1 g).1, fun h g => congrArg Prod.fst (f.2 h g)⟩,
         ⟨fun g => (f.1 g).2, fun h g => congrArg Prod.snd (f.2 h g)⟩)
      invFun := fun f => ⟨fun g => (f.1.1 g, f.2.1 g), fun h g =>
        Prod.ext (f.1.2 h g) (f.2.2 h g)⟩
      left_inv := by intro f; rfl
      right_inv := by intro f; rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    (by intro g; ext f <;> rfl)

/-- Proposition 3.2: the two operations in parabolic induction distribute over sums. -/
noncomputable def inducedTensorProductDirectSum {U : Type*}
    [AddCommGroup U] [Module k U] (φ : H →* G)
    (ρ : Representation k H V) (σ : Representation k H W) (τ : Representation k H U) :
    (Representation.coind φ (ρ.tprod (σ.prod τ))).Equiv
      ((Representation.coind φ (ρ.tprod σ)).prod (Representation.coind φ (ρ.tprod τ))) :=
  (coindEquiv φ (tensorProductDirectSum ρ σ τ)).trans (coindProduct φ _ _)

/-- Transitivity of induction, with the explicit evaluation and currying maps. -/
def coindTransitivity (φ : H →* K) (ψ : K →* G) (ρ : Representation k H V) :
    (Representation.coind ψ (Representation.coind φ ρ)).Equiv
      (Representation.coind (ψ.comp φ) ρ) :=
  Representation.Equiv.mk
    { toFun := fun f => ⟨fun g => (f.1 g).1 1, by
        intro h g
        change (f.1 (ψ (φ h) * g)).1 1 = ρ h ((f.1 g).1 1)
        rw [f.2 (φ h) g]
        change (f.1 g).1 (1 * φ h) = _
        simpa using (f.1 g).2 h 1⟩
      invFun := fun f => ⟨fun g => ⟨fun a => f.1 (ψ a * g), by
        intro h a
        simp only [map_mul, mul_assoc]
        exact f.2 h (ψ a * g)⟩, by
          intro a g
          apply Subtype.ext
          funext b
          change f.1 (ψ b * (ψ a * g)) = f.1 (ψ (b * a) * g)
          simp [mul_assoc]⟩
      left_inv := by
        intro f
        apply Subtype.ext
        funext g
        apply Subtype.ext
        funext a
        change (f.1 (ψ a * g)).1 1 = (f.1 g).1 a
        rw [f.2 a g]
        change (f.1 g).1 (1 * a) = _
        simp
      right_inv := by intro f; apply Subtype.ext; funext g; simp
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    (by intro g; ext f x; rfl)

end FiniteGeneralLinear
