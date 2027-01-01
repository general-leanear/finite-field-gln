module

public import FiniteGeneralLinear.FiniteGroup.Induction.InductionRelabeling

/-!
# Conjugating the inducing homomorphism

Left translation of induced functions realizes conjugacy invariance of induction.
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {k H G V : Type*} [CommRing k] [Group H] [Group G]
  [AddCommGroup V] [Module k V]

/-- Conjugate inducing data define equivalent ambient representations. -/
def coindConjugation (φ : H →* G) (w : G) (ρ : Representation k H V) :
    (Representation.coind ((MulAut.conj w).toMonoidHom.comp φ) ρ).Equiv
      (Representation.coind φ ρ) :=
  Representation.Equiv.mk
    { toFun := fun f => ⟨fun g => f.val (w * g), by
        intro h g
        have hf := f.property h (w * g)
        change f.val ((w * φ h * w⁻¹) * (w * g)) = ρ h (f.val (w * g)) at hf
        simpa only [mul_assoc, inv_mul_cancel_left] using hf⟩
      invFun := fun f => ⟨fun g => f.val (w⁻¹ * g), by
        intro h g
        change f.val (w⁻¹ * ((w * φ h * w⁻¹) * g)) = ρ h (f.val (w⁻¹ * g))
        simpa only [mul_assoc, inv_mul_cancel_left] using f.property h (w⁻¹ * g)⟩
      left_inv := by intro f; ext g; change f.val (w * (w⁻¹ * g)) = f.val g; simp
      right_inv := by intro f; ext g; change f.val (w⁻¹ * (w * g)) = f.val g; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (by intro g; ext f x; exact congrArg f.val (mul_assoc w x g))

end FiniteGeneralLinear
