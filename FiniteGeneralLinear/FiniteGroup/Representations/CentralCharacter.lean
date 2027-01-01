module

public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterSpaces

/-! # Central characters of irreducible representations

## References

- Related central-character property of Bessel functions: Math738Lectures, §“Bessel functions,”
  and Lemma 6.3; Carmon2023, §4.2.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G Z V : Type*} [Field k] [IsAlgClosed k] [Group G] [Group Z]
  [AddCommGroup V] [Module k V] [Module.Finite k V]
  (ρ : Representation k G V) [Representation.IsIrreducible ρ]

/-- Schur's identification of the intertwining algebra with the scalar field. -/
def schurScalarEquiv : (ρ.IntertwiningMap ρ) ≃ₐ[k] k :=
  (AlgEquiv.ofBijective (Algebra.ofId k (ρ.IntertwiningMap ρ))
    Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed).symm

theorem schurScalarEquiv_spec (A : ρ.IntertwiningMap ρ) :
    A = schurScalarEquiv ρ A • 1 := by
  have h := (schurScalarEquiv ρ).symm_apply_apply A
  exact h.symm

/-- A central group action takes values in the intertwining algebra. -/
def centralAction (z : Z →* G) (hz : ∀ a g, z a * g = g * z a) :
    Z →* (ρ.IntertwiningMap ρ) where
  toFun a := {
    toLinearMap := ρ (z a)
    isIntertwining' g := by
      change ρ (z a) * ρ g = ρ g * ρ (z a)
      rw [← ρ.map_mul, ← ρ.map_mul, hz] }
  map_one' := by
    apply Representation.IntertwiningMap.ext
    change ρ (z 1) = 1
    rw [map_one, map_one]
  map_mul' a b := by
    apply Representation.IntertwiningMap.ext
    change ρ (z (a * b)) = ρ (z a) * ρ (z b)
    rw [map_mul, map_mul]

/-- The central character pulled back to any group mapping into the center. -/
def centralCharacterAlong (z : Z →* G) (hz : ∀ a g, z a * g = g * z a) : Character k Z :=
  ((schurScalarEquiv ρ).toMonoidHom.comp (centralAction ρ z hz)).toHomUnits

theorem centralCharacterAlong_action (z : Z →* G) (hz : ∀ a g, z a * g = g * z a) (a : Z) :
    ρ (z a) = (centralCharacterAlong ρ z hz a : k) • 1 := by
  exact congrArg (fun A : ρ.IntertwiningMap ρ => A.toLinearMap)
    (schurScalarEquiv_spec ρ (centralAction ρ z hz a))

end FiniteGeneralLinear
