module

public import FiniteGeneralLinear.FiniteGroup.Jacquet.Jacquet
public import Mathlib.Tactic.Group

/-! # Normalizing the restriction of an extending character -/

@[expose] public section

namespace FiniteGeneralLinear

variable {k G : Type*} [CommRing k] [Group G]

/-- A character on a larger subgroup is invariant under its conjugation
on a normal subgroup.

Reference: Related extension of character eigenspaces: Carmon2023,
§2.1, Definition 2.2 (a
subgroup preserving the Jacquet character); §4.1.1, Lemmas 4.8 and 4.10 (extension of unipotent
characters); Theorem 3.15.
-/
theorem preservesCharacter_of_extension (H K : Subgroup G) (hHK : H ≤ K)
    (χ : Character k H) (η : Character k K)
    (hχ : ∀ h : H, η (Subgroup.inclusion hHK h) = χ h)
    (hnormal : ∀ (g : K) (h : H), g.val⁻¹ * h.val * g.val ∈ H) (g : K) :
    PreservesCharacter H χ g.val := by
  intro h
  let h' : H := ⟨g.val⁻¹ * h.val * g.val, hnormal g h⟩
  refine ⟨h', ?_, ?_⟩
  · change h.val * g.val = g.val * (g.val⁻¹ * h.val * g.val)
    group
  · rw [← hχ h', ← hχ h]
    have he : Subgroup.inclusion hHK h' = g⁻¹ * Subgroup.inclusion hHK h * g := Subtype.ext rfl
    rw [he, map_mul, map_mul, map_inv]
    simp [mul_comm]

end FiniteGeneralLinear
