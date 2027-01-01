module

public import FiniteGeneralLinear.Whittaker.Models.Bessel
public import FiniteGeneralLinear.ParabolicInduction.Blocks.GeneralLinearCongr

/-! # Whittaker constructions under equality of the degree

## References

- Related branching-degree calculation: Carmon2023, §5.1, equations
(5.1)–(5.2), and Lemmas
  5.2–5.4.
-/

@[expose] public section

namespace FiniteGeneralLinear.Whittaker

variable {F V : Type*} [Field F] {m n : ℕ} [AddCommGroup V] [Module ℂ V]

theorem vectors_degree_transport (h : m = n)
    (π : Representation ℂ (GeneralLinear n F) V) (ψ : AddChar F ℂ) :
    vectors (π.comp (generalLinearCongr h).toMonoidHom) ψ = vectors π ψ := by
  subst n
  rfl

theorem isGeneric_degree_transport (h : m = n)
    (π : Representation ℂ (GeneralLinear n F) V) (ψ : AddChar F ℂ) :
    IsGeneric (π.comp (generalLinearCongr h).toMonoidHom) ψ ↔ IsGeneric π ψ := by
  rw [IsGeneric, vectors_degree_transport]
  rfl

theorem bessel_degree_transport [Finite F] (h : m = n)
    (π : Representation ℂ (GeneralLinear n F) V) (ψ : AddChar F ℂ)
    (g : GeneralLinear m F) :
    bessel (π.comp (generalLinearCongr h).toMonoidHom) ψ g =
      bessel π ψ (generalLinearCongr h g) := by
  subst n
  rfl

end FiniteGeneralLinear.Whittaker
