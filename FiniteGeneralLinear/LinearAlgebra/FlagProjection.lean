module

public import FiniteGeneralLinear.LinearAlgebra.FlagComplement
public import Mathlib.LinearAlgebra.Projection

/-!
# Projection onto a subspace preserving a flag

A complement to `A` splitting all stages of a finite flag gives a projection
onto `A` preserving those stages. Composing this projection with a map on `A`
extends that map while retaining the flag conditions on its kernel and image.
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {E V : Type*} [DivisionRing E] [AddCommGroup V] [Module E V]

/-- A subspace admits a linear retraction preserving every stage of a
finite increasing flag. -/
theorem exists_projection_preserving_flag (A : Submodule E V) {r : ℕ}
    (F : Fin r → Submodule E V) (hF : Monotone F) :
    ∃ p : V →ₗ[E] A, (∀ a : A, p a.val = a) ∧
      ∀ i x, x ∈ F i → (p x).val ∈ F i := by
  obtain ⟨T, hAT, hsplit⟩ := exists_isCompl_splitting_flag A F hF
  let p := A.projectionOnto T hAT
  refine ⟨p, Submodule.projectionOnto_apply_left hAT, ?_⟩
  intro i x hx
  rw [hsplit i] at hx
  obtain ⟨a, ha, t, ht, hat⟩ := Submodule.mem_sup.mp hx
  have he : p (a + t) = (⟨a, ha.2⟩ : A) := by
    rw [map_add]
    change A.projectionOnto T hAT a + A.projectionOnto T hAT t = _
    rw [Submodule.projectionOnto_apply_left hAT ⟨a, ha.2⟩,
      Submodule.projectionOnto_apply_right hAT ⟨t, ht.2⟩, add_zero]
  rw [← hat, he]
  exact ha.1

end FiniteGeneralLinear
