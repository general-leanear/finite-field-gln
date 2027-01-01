module

public import FiniteGeneralLinear.FiniteGroup.RootExchange.CommutatorPairing
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Root exchange (Lemma 2.3)

The source's `B = CY` and `D = CX` are specified by their factorizations.
The characters `χB,χD` are the extensions in the statement, restricted to `χ`
on `C` and to the trivial character on `Y,X`, respectively.
-/

@[expose] public section

namespace FiniteGeneralLinear

open scoped IsMulCommutative

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V) (C X Y : Subgroup G) (χ : Character ℂ C)
  [Fintype X] [Fintype Y] [IsMulCommutative X] [IsMulCommutative Y]
  (hX : ∀ x : X, PreservesCharacter C χ x)
  (hY : ∀ y : Y, PreservesCharacter C χ y)
  (hcomm : ∀ (x : X) (y : Y), (y : G)⁻¹ * (x : G)⁻¹ * y * x ∈ C)
  (hcharsY : Function.Surjective (commutatorPairing C X Y χ hX hY hcomm))
  (hcharsX : Function.Surjective (reversePairing (commutatorPairing C X Y χ hX hY hcomm)))

/-- Lemma 2.3, with the source's character-surjectivity hypotheses. -/
noncomputable def rootExchangeJoint : jointJacquet ρ C χ Y ≃ₗ[ℂ] jointJacquet ρ C χ X :=
  rootExchangeJacquet ρ C X Y χ hX hY (commutatorPairing C X Y χ hX hY hcomm)
    (fun x y => ⟨⟨_, hcomm x y⟩, rfl, rfl⟩)
    (leftNondegenerate_of_surjective_reverse _ hcharsX)
    (reverse_leftNondegenerate_of_surjective _ hcharsY)

/-- The root-exchange map is exactly the unnormalized sum prescribed in the thesis.

Reference: Carmon2023, §2.1, Lemma 2.3 (root-exchange averaging);
related general root exchange:
Theorem 6.18.
-/
theorem rootExchangeJoint_apply (v : jointJacquet ρ C χ Y) :
    (rootExchangeJoint ρ C X Y χ hX hY hcomm hcharsY hcharsX v).val =
      ∑ x : X, ρ x v.val := by
  change (sumAction (jacquetRepresentation ρ C X χ hX) ⟨v.val, v.property.1⟩).val = _
  simp [sumAction_apply, jacquetRepresentation]

/-- Lemma 2.3 for the extended characters on `B = CY` and `D = CX`. -/
noncomputable def rootExchangeTheorem (B D : Subgroup G)
    (χB : Character ℂ B) (χD : Character ℂ D)
    (hCB : C ≤ B) (hYB : Y ≤ B) (hCD : C ≤ D) (hXD : X ≤ D)
    (hB : ∀ b : B, ∃ (c : C) (y : Y), (b : G) = (c : G) * y)
    (hD : ∀ d : D, ∃ (c : C) (x : X), (d : G) = (c : G) * x)
    (hχBC : ∀ c : C, χB (Subgroup.inclusion hCB c) = χ c)
    (hχBY : ∀ y : Y, χB (Subgroup.inclusion hYB y) = 1)
    (hχDC : ∀ c : C, χD (Subgroup.inclusion hCD c) = χ c)
    (hχDX : ∀ x : X, χD (Subgroup.inclusion hXD x) = 1) :
    jacquet ρ B χB ≃ₗ[ℂ] jacquet ρ D χD := by
  rw [jacquet_eq_jointJacquet ρ C χ Y B χB hCB hYB hB hχBC hχBY,
    jacquet_eq_jointJacquet ρ C χ X D χD hCD hXD hD hχDC hχDX]
  exact rootExchangeJoint ρ C X Y χ hX hY hcomm hcharsY hcharsX

end FiniteGeneralLinear
