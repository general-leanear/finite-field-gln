module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Complex.Basic

/-!
# Conjugation of complex characters

Averaging the standard Hermitian form makes every finite matrix group unitary
for a positive definite Gram matrix. This proves the conjugation identity
without imposing a pre-existing inner product on the representation space.

## References

- Related character conjugation and duality: Carmon2023, §2.1,
character-space preliminaries;
  Math738Lectures, Chapter 2, “Harmonic analysis for finite groups.”
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped ComplexOrder

variable {G ι : Type*} [Group G] [Finite G] [Fintype ι] [DecidableEq ι]

/-- Conjugating the trace of a finite matrix representation inverts its argument. -/
theorem matrix_character_conj (M : G →* Matrix ι ι ℂ) (h : G) :
    star (Matrix.trace (M h)) = Matrix.trace (M h⁻¹) := by
  classical
  let := Fintype.ofFinite G
  let B : Matrix ι ι ℂ := ∑ g, (M g).conjTranspose * M g
  have hB : B.PosDef := Matrix.posDef_sum Finset.univ_nonempty (fun g _ =>
    Matrix.PosDef.conjTranspose_mul_self _
      (Matrix.mulVec_injective_of_isUnit ((Group.isUnit g).map M)))
  have hinv : (M h).conjTranspose * B * M h = B := by
    simp only [B, Finset.mul_sum, Finset.sum_mul]
    calc
      ∑ g, (M h).conjTranspose * ((M g).conjTranspose * M g) * M h =
          ∑ g, (M (g * h)).conjTranspose * M (g * h) := by
        apply Finset.sum_congr rfl
        intro g _
        simp only [map_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = ∑ g, (M g).conjTranspose * M g :=
        Equiv.sum_comp (Equiv.mulRight h) (fun g => (M g).conjTranspose * M g)
  have hcomm : (M h).conjTranspose * B = B * M h⁻¹ := by
    have he := congrArg (fun A : Matrix ι ι ℂ => A * M h⁻¹) hinv
    simpa only [Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one] using he
  obtain ⟨U, hU⟩ := hB.isUnit
  have he : (M h).conjTranspose = U.val * M h⁻¹ * U.inv := by
    have ht := congrArg (fun A : Matrix ι ι ℂ => A * U.inv) hcomm
    simpa only [← hU, Matrix.mul_assoc, U.val_inv, Matrix.mul_one] using ht
  rw [← Matrix.trace_conjTranspose, he]
  exact Matrix.trace_units_conj U (M h⁻¹)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

/-- The character of any finite-dimensional complex representation satisfies
`conj χ(g) = χ(g⁻¹)`.
-/
theorem character_conj (ρ : Representation ℂ G V) (g : G) :
    star (ρ.character g) = ρ.character g⁻¹ := by
  classical
  let b := Module.finBasis ℂ V
  let M := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp ρ
  change star (LinearMap.trace ℂ V (ρ g)) = LinearMap.trace ℂ V (ρ g⁻¹)
  rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ b]
  exact matrix_character_conj M g

end FiniteGeneralLinear
