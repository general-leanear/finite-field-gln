module

public import FiniteGeneralLinear.FiniteGroup.Bessel.CharacterBessel

/-! # Changing a Bessel character by conjugation -/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V : Type*} [Field k] [CharZero k] [Group G]
  [AddCommGroup V] [Module k V] [Module.Finite k V]

omit [Module.Finite k V] [CharZero k] in
/-- Conjugation of the subgroup character is the corresponding conjugation of the argument.

Reference: Roditty2010, Chapter 6, §6.1, pp. 38–41; Math738Lectures, Chapter 6, §“Bessel
functions,” and Chapter 7, Exercise 7.2.
-/
theorem besselCoefficient_conjugate (ρ : Representation k G V)
    (H : Subgroup G) [Fintype H] (χ : Character k H) (d : G) (e : H ≃* H)
    (he : ∀ u : H, u.val * d = d * (e u).val) (g : G) :
    besselCoefficient ρ H (χ.comp e.toMonoidHom) g =
      besselCoefficient ρ H χ (d⁻¹ * g * d) := by
  classical
  rw [besselCoefficient_sum, besselCoefficient_sum]
  congr 1
  conv_rhs => rw [← Equiv.sum_comp e.toEquiv]
  apply Finset.sum_congr rfl
  intro u _
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  congr 1
  change ρ.character (g * u.val) = ρ.character (d⁻¹ * g * d * (e u).val)
  have hx : d⁻¹ * g * d * (e u).val = d⁻¹ * (g * u.val) * d := by
    rw [mul_assoc (d⁻¹ * g) d, ← he]
    group
  rw [hx]
  simpa only [inv_inv] using (Representation.char_conj ρ (g * u.val) d⁻¹).symm

end FiniteGeneralLinear
