module

public import FiniteGeneralLinear.FiniteGroup.RootExchange.RootExchangeJacquet

/-!
# The commutator pairing in Lemma 2.3

Preservation of the character makes the scalar commutator multiplicative in
both variables, even when the commutators themselves are not central.

## References

- Carmon2023, Lemma 2.3.
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {k G : Type*} [CommRing k] [Group G]
  (C X Y : Subgroup G) (χ : Character k C)
  (hX : ∀ x : X, PreservesCharacter C χ x)
  (hY : ∀ y : Y, PreservesCharacter C χ y)
  (hcomm : ∀ (x : X) (y : Y), (y : G)⁻¹ * (x : G)⁻¹ * y * x ∈ C)

/-- Evaluate `χ` on the commutator `y⁻¹ x⁻¹ y x`, which lies in its defining subgroup. -/
def commutatorScalar (x : X) (y : Y) : kˣ :=
  χ ⟨(y : G)⁻¹ * (x : G)⁻¹ * y * x, hcomm x y⟩

include hX in
theorem commutatorScalar_mul_left (x₁ x₂ : X) (y : Y) :
    commutatorScalar C X Y χ hcomm (x₁ * x₂) y =
      commutatorScalar C X Y χ hcomm x₁ y * commutatorScalar C X Y χ hcomm x₂ y := by
  obtain ⟨z, hz, hχ⟩ := (hX x₂).conjugate
    (⟨(y : G)⁻¹ * (x₁ : G)⁻¹ * y * x₁, hcomm x₁ y⟩ : C)
  have he : (⟨(y : G)⁻¹ * ((x₁ * x₂ : X) : G)⁻¹ * y * (x₁ * x₂),
      hcomm (x₁ * x₂) y⟩ : C) =
      ⟨(y : G)⁻¹ * (x₂ : G)⁻¹ * y * x₂, hcomm x₂ y⟩ * z := by
    apply Subtype.ext
    change (y : G)⁻¹ * ((x₁ : G) * x₂)⁻¹ * y * ((x₁ : G) * x₂) =
      ((y : G)⁻¹ * (x₂ : G)⁻¹ * y * x₂) * z
    rw [← hz]
    group
  unfold commutatorScalar
  simp only [Subgroup.coe_mul] at he ⊢
  rw [he, map_mul, hχ, mul_comm]

include hY in
theorem commutatorScalar_mul_right (x : X) (y₁ y₂ : Y) :
    commutatorScalar C X Y χ hcomm x (y₁ * y₂) =
      commutatorScalar C X Y χ hcomm x y₁ * commutatorScalar C X Y χ hcomm x y₂ := by
  obtain ⟨z, hz, hχ⟩ := (hY y₂).conjugate
    (⟨(y₁ : G)⁻¹ * (x : G)⁻¹ * y₁ * x, hcomm x y₁⟩ : C)
  have he : (⟨((y₁ * y₂ : Y) : G)⁻¹ * (x : G)⁻¹ * (y₁ * y₂) * x,
      hcomm x (y₁ * y₂)⟩ : C) =
      z * ⟨(y₂ : G)⁻¹ * (x : G)⁻¹ * y₂ * x, hcomm x y₂⟩ := by
    apply Subtype.ext
    change ((y₁ : G) * y₂)⁻¹ * (x : G)⁻¹ * ((y₁ : G) * y₂) * x =
      (z : G) * ((y₂ : G)⁻¹ * (x : G)⁻¹ * y₂ * x)
    rw [← hz]
    group
  unfold commutatorScalar
  simp only [Subgroup.coe_mul] at he ⊢
  rw [he, map_mul, hχ]

/-- The bicharacter `χ(y⁻¹x⁻¹yx)` from Lemma 2.3. -/
def commutatorPairing : X →* Y →* kˣ where
  toFun x :=
    { toFun := commutatorScalar C X Y χ hcomm x
      map_one' := by
        have he : (⟨(1 : G)⁻¹ * (x : G)⁻¹ * 1 * x, hcomm x 1⟩ : C) = 1 := by
          apply Subtype.ext
          simp
        simpa only [commutatorScalar, Subgroup.coe_one, he] using χ.map_one
      map_mul' := commutatorScalar_mul_right C X Y χ hY hcomm x }
  map_one' := by
    apply MonoidHom.ext
    intro y
    have he : (⟨(y : G)⁻¹ * (1 : G)⁻¹ * y * 1, hcomm 1 y⟩ : C) = 1 := by
      apply Subtype.ext
      simp
    change commutatorScalar C X Y χ hcomm 1 y = 1
    simpa only [commutatorScalar, Subgroup.coe_one, he] using χ.map_one
  map_mul' x₁ x₂ := by
    apply MonoidHom.ext
    intro y
    exact commutatorScalar_mul_left C X Y χ hX hcomm x₁ x₂ y

end FiniteGeneralLinear
