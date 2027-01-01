module

public import FiniteGeneralLinear.ParabolicInduction.Products.Basic
public import FiniteGeneralLinear.FiniteGroup.Jacquet.JacquetDuality

/-! # Contragredience preserves cuspidality

## References

- Carmon2023, Definition 3.17 (cuspidality via Jacquet vanishing);
Math738Lectures, Chapter 4,
  section on cuspidal representations.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F k V : Type*} [Field F] [Finite F] [Field k] [CharZero k]
  [AddCommGroup V] [Module k V] [Module.Finite k V] {n : ℕ}

theorem isCuspidal_dual_iff (π : Representation k (GeneralLinear n F) V) :
    IsCuspidal π.dual ↔ IsCuspidal π := by
  have he (μ : Composition n) :
      jacquet π.dual (unipotentRadical μ) 1 = ⊥ ↔ jacquet π (unipotentRadical μ) 1 = ⊥ := by
    rw [← Submodule.finrank_eq_zero, ← Submodule.finrank_eq_zero]
    have h := finrank_jacquet_dual π (unipotentRadical μ) 1
    have hi : (1 : Character k (unipotentRadical (F := F) μ))⁻¹ = 1 := by
      ext u
      simp
    rw [hi] at h
    exact (congrArg (· = 0) h).to_iff
  simp only [IsCuspidal, he]

theorem IsCuspidal.dual {π : Representation k (GeneralLinear n F) V}
    (hπ : IsCuspidal π) : IsCuspidal π.dual := (isCuspidal_dual_iff π).mpr hπ

end FiniteGeneralLinear
