module

public import FiniteGeneralLinear.FiniteGroup.Representations.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Endomorphism eigencharacters of multiplicity-one constituents

A nonzero intertwiner spanning a one-dimensional Hom space is an
eigenvector for every endomorphism of its target. The eigenvalues form
an algebra homomorphism, giving a character of that endomorphism algebra.

## References

- Carmon2023, §5.3, the one-dimensional
Hecke characters in Proposition 5.24.
-/

@[expose] public section
noncomputable section
namespace FiniteGeneralLinear
variable {K G V W : Type*} [Field K] [Monoid G]
  [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]
  {ρ : Representation K G V} {σ : Representation K G W}

/-- Every endomorphism acts by a scalar on a one-dimensional intertwining space. -/
theorem exists_scalar_comp_of_finrank_eq_one
    (hm : Module.finrank K (ρ.IntertwiningMap σ) = 1)
    (ι : ρ.IntertwiningMap σ) (hι : ι ≠ 0) (A : σ.IntertwiningMap σ) :
    ∃ a : K, A.comp ι = a • ι := by
  let := Module.addCommMonoidToAddCommGroup K (M := W)
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' ι hι).mp hm (A.comp ι)
  exact ⟨a, ha.symm⟩

/-- The endomorphism eigencharacter on a fixed nonzero multiplicity-one embedding. -/
def multiplicityOneEigencharacter
    (hm : Module.finrank K (ρ.IntertwiningMap σ) = 1)
    (ι : ρ.IntertwiningMap σ) (hι : ι ≠ 0) : (σ.IntertwiningMap σ) →ₐ[K] K := by
  let := Module.addCommMonoidToAddCommGroup K (M := W)
  let a (A : σ.IntertwiningMap σ) :=
    (exists_scalar_comp_of_finrank_eq_one hm ι hι A).choose
  have ha (A : σ.IntertwiningMap σ) : A.comp ι = a A • ι :=
    (exists_scalar_comp_of_finrank_eq_one hm ι hι A).choose_spec
  have hc (x y : K) (h : x • ι = y • ι) : x = y := smul_left_injective K hι h
  refine
    { toFun := a
      map_zero' := by
        apply hc
        rw [← ha]
        ext v
        simp
      map_one' := by
        apply hc
        rw [← ha]
        ext v
        simp
      map_add' := fun A B => by
        apply hc
        rw [← ha, add_smul, ← ha A, ← ha B]
        ext v
        simp
      map_mul' := fun A B => by
        apply hc
        rw [← ha]
        change A.comp (B.comp ι) = _
        rw [ha B, Representation.IntertwiningMap.comp_smul, ha A, smul_smul, mul_comm]
      commutes' := fun x => by
        apply hc
        rw [← ha]
        ext v
        simp }

/-- The chosen embedding is an eigenvector for the endomorphism eigencharacter. -/
theorem multiplicityOneEigencharacter_comp
    (hm : Module.finrank K (ρ.IntertwiningMap σ) = 1)
    (ι : ρ.IntertwiningMap σ) (hι : ι ≠ 0) (A : σ.IntertwiningMap σ) :
    A.comp ι = multiplicityOneEigencharacter hm ι hι A • ι :=
  (exists_scalar_comp_of_finrank_eq_one hm ι hι A).choose_spec
end FiniteGeneralLinear
