module

public import FiniteGeneralLinear.FiniteGroup.Representations.RepresentationEquivalences
public import FiniteGeneralLinear.FiniteGroup.Constituents.SubrepresentationFunctors
public import Mathlib.RepresentationTheory.Character

/-!
# Twisting representations by one-dimensional characters

## References

- Related determinant-character twist: Carmon2023, §2.1,
character-space setup; §3.1, Propositions
  3.2–3.4 (induction and tensor operations).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Tensoring with a one-dimensional character, on the original vector space. -/
def characterTwist (ρ : Representation k G V) (χ : G →* kˣ) : Representation k G V where
  toFun g := (χ g : k) • ρ g
  map_one' := by simp
  map_mul' g h := by simp [smul_smul, mul_comm]

@[simp]
theorem characterTwist_apply (ρ : Representation k G V) (χ : G →* kˣ) (g : G) (v : V) :
    characterTwist ρ χ g v = (χ g : k) • ρ g v := rfl

@[simp]
theorem characterTwist_one (ρ : Representation k G V) : characterTwist ρ 1 = ρ := by
  ext g v
  simp

theorem characterTwist_twice (ρ : Representation k G V) (χ ω : G →* kˣ) :
    characterTwist (characterTwist ρ χ) ω = characterTwist ρ (ω * χ) := by
  ext g v
  simp [smul_smul]

/-- Twisting does not change the lattice of invariant subspaces. -/
def characterTwistSubrepresentationEquiv (ρ : Representation k G V) (χ : G →* kˣ) :
    Subrepresentation ρ ≃o Subrepresentation (characterTwist ρ χ) where
  toFun S := ⟨S.toSubmodule, fun g v hv => S.toSubmodule.smul_mem _
    (S.apply_mem_toSubmodule g hv)⟩
  invFun S := ⟨S.toSubmodule, fun g v hv => by
    have he := S.toSubmodule.smul_mem ((χ g : k)⁻¹) (S.apply_mem_toSubmodule g hv)
    simpa only [characterTwist_apply, smul_smul, inv_mul_cancel₀ (χ g).ne_zero, one_smul] using he⟩
  left_inv S := by cases S; rfl
  right_inv S := by cases S; rfl
  map_rel_iff' := Iff.rfl

instance characterTwist_irreducible (ρ : Representation k G V) (χ : G →* kˣ)
    [Representation.IsIrreducible ρ] : Representation.IsIrreducible (characterTwist ρ χ) :=
  (characterTwistSubrepresentationEquiv ρ χ).isSimpleOrder_iff.mp inferInstance

/-- Equivariant maps remain equivariant after twisting both sides. -/
def characterTwistMap {ρ : Representation k G V} {σ : Representation k G W}
    (A : ρ.IntertwiningMap σ) (χ : G →* kˣ) :
    (characterTwist ρ χ).IntertwiningMap (characterTwist σ χ) where
  toLinearMap := A.toLinearMap
  isIntertwining' g := by ext v; simp [A.isIntertwining]

/-- Twist both sides of an equivariant linear equivalence by the same multiplicative character. -/
def characterTwistEquiv {ρ : Representation k G V} {σ : Representation k G W}
    (e : ρ.Equiv σ) (χ : G →* kˣ) :
    (characterTwist ρ χ).Equiv (characterTwist σ χ) :=
  Representation.Equiv.mk e.toLinearEquiv (characterTwistMap e.toIntertwiningMap χ).isIntertwining'

theorem IsSubrepresentation.characterTwist {ρ : Representation k G V} {σ : Representation k G W}
    (h : IsSubrepresentation ρ σ) (χ : G →* kˣ) :
    IsSubrepresentation (characterTwist ρ χ) (characterTwist σ χ) := by
  obtain ⟨A, hA⟩ := h
  exact ⟨characterTwistMap A χ, hA⟩

theorem characterTwist_character (ρ : Representation k G V)
    (χ : G →* kˣ) (g : G) :
    (characterTwist ρ χ).character g = (χ g : k) * ρ.character g := by
  change LinearMap.trace k V ((χ g : k) • ρ g) = _
  rw [map_smul, smul_eq_mul]
  rfl

/-- Twisting commutes with pullback along a group homomorphism. -/
theorem characterTwist_comp {H : Type*} [Group H] (ρ : Representation k G V)
    (χ : G →* kˣ) (f : H →* G) :
    (characterTwist ρ χ).comp f = characterTwist (ρ.comp f) (χ.comp f) := rfl

end FiniteGeneralLinear
