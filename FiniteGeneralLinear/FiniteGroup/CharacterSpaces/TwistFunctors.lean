module

public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterTwist
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorProduct
public import Mathlib.RepresentationTheory.Coinduced

/-!
# Character twists and induction
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G H V : Type*} [Field k] [Group G] [Group H]
  [AddCommGroup V] [Module k V]

/-- Multiplication by the character on the inducing functions commutes twisting with coinduction. -/
def coindTwistEquiv (φ : H →* G) (ρ : Representation k H V) (χ : G →* kˣ) :
    (characterTwist (Representation.coind φ ρ) χ).Equiv
      (Representation.coind φ (characterTwist ρ (χ.comp φ))) :=
  Representation.Equiv.mk
    { toFun := fun f => ⟨fun g => (χ g : k) • f.val g, by
        intro h g
        change (χ (φ h * g) : k) • f.val (φ h * g) =
          characterTwist ρ (χ.comp φ) h ((χ g : k) • f.val g)
        rw [f.property h g]
        simp only [map_mul, Units.val_mul, characterTwist_apply,
          MonoidHom.comp_apply, map_smul, mul_smul]
        exact smul_comm _ _ _⟩
      invFun := fun f => ⟨fun g => (χ g : k)⁻¹ • f.val g, by
        intro h g
        change (χ (φ h * g) : k)⁻¹ • f.val (φ h * g) =
          ρ h ((χ g : k)⁻¹ • f.val g)
        rw [f.property h g]
        simp [characterTwist_apply, smul_smul]⟩
      left_inv := by intro f; apply Subtype.ext; funext g; simp [smul_smul]
      right_inv := by intro f; apply Subtype.ext; funext g; simp [smul_smul]
      map_add' := by intros; apply Subtype.ext; funext g; simp [smul_add]
      map_smul' := by
        intro c f
        apply Subtype.ext
        funext g
        change (χ g : k) • (c • f.val g) = c • ((χ g : k) • f.val g)
        exact smul_comm _ _ _ }
    (by
      intro g
      apply LinearMap.ext
      intro f
      apply Subtype.ext
      funext x
      change (χ x : k) • ((χ g : k) • f.val (x * g)) = (χ (x * g) : k) • f.val (x * g)
      simp [mul_smul])

/-- A character twist distributes over an external tensor product of two
representations, with the product of the two pulled-back characters. -/
theorem characterTwist_externalTensor {W : Type*} [AddCommGroup W] [Module k W]
    (ρ : Representation k G V) (τ : Representation k H W)
    (χ : G →* kˣ) (ψ : H →* kˣ) :
    characterTwist (externalTensor ρ τ)
        ((χ.comp (MonoidHom.fst G H)) * (ψ.comp (MonoidHom.snd G H))) =
      externalTensor (characterTwist ρ χ) (characterTwist τ ψ) := by
  apply MonoidHom.ext
  intro g
  apply TensorProduct.ext
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro w
  change ((χ g.1 : k) * (ψ g.2 : k)) • (ρ g.1 v ⊗ₜ[k] τ g.2 w) =
    ((χ g.1 : k) • ρ g.1 v) ⊗ₜ[k] ((ψ g.2 : k) • τ g.2 w)
  exact (TensorProduct.smul_tmul_smul (χ g.1 : k) (ψ g.2 : k) (ρ g.1 v) (τ g.2 w)).symm

variable {I : Type*} [Fintype I] {G' V' : I → Type*}
  [∀ i, Group (G' i)] [∀ i, AddCommGroup (V' i)] [∀ i, Module k (V' i)]

/-- The product character on a product of groups. -/
def piCharacter (χ : ∀ i, G' i →* kˣ) : (∀ i, G' i) →* kˣ where
  toFun g := ∏ i, χ i (g i)
  map_one' := by simp
  map_mul' _ _ := by simp [Finset.prod_mul_distrib]

/-- A character twist distributes over an external tensor product.

Reference: Related twist compatibility with induction: Carmon2023,
§3.1, Propositions 3.2–3.4.
-/
theorem characterTwist_tensorFamily (ρ : ∀ i, Representation k (G' i) (V' i))
    (χ : ∀ i, G' i →* kˣ) :
    characterTwist (externalTensorFamily ρ) (piCharacter χ) =
      externalTensorFamily (fun i => characterTwist (ρ i) (χ i)) := by
  apply MonoidHom.ext
  intro g
  have he := (PiTensorProduct.mapMultilinear k V' V').map_smul_univ
    (fun i => (χ i (g i) : k)) (fun i => ρ i (g i))
  change (↑(∏ i, χ i (g i)) : k) • PiTensorProduct.map (fun i => ρ i (g i)) =
    PiTensorProduct.map (fun i => (χ i (g i) : k) • ρ i (g i))
  rw [Units.coe_prod]
  exact he.symm

end FiniteGeneralLinear
