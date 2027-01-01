module

public import FiniteGeneralLinear.FiniteGroup.Characters.CharacterDecomposition
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # The regular character and the finite-group Fourier delta identity

## References

- Related regular representation and character decomposition:
Carmon2023, §2.1, character-theory
  preliminaries; Math738Lectures, Chapter 2, “Harmonic analysis for finite groups.”
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G : Type*} [Field k] [Group G]

/-- Right translation on all scalar functions on a group. -/
def functionRegular : Representation k G (G → k) where
  toFun g := {
    toFun f x := f (x * g)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  map_one' := by ext f x; simp
  map_mul' g h := by ext f x; simp [mul_assoc]

@[simp]
theorem functionRegular_apply (g : G) (f : G → k) (x : G) :
    functionRegular (k := k) g f x = f (x * g) := rfl

variable [Fintype G]

open Classical in
omit [Fintype G] in
theorem functionRegular_character [Finite G] (g : G) :
    (functionRegular (k := k) (G := G)).character g =
      if g = 1 then (Nat.card G : k) else 0 := by
  classical
  let := Fintype.ofFinite (G)
  rw [Representation.character,
    LinearMap.trace_eq_matrix_trace k (Pi.basisFun k G), LinearMap.toMatrix_eq_toMatrix']
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix'_apply,
    functionRegular_apply, Pi.single_apply]
  by_cases hg : g = 1
  · simp [hg]
  · have hn (x : G) : x * g ≠ x := by simpa using hg
    simp [hn, hg]

variable [CharZero k] [IsAlgClosed k]

omit [IsAlgClosed k] [Fintype G] in
theorem regular_multiplicity [Finite G] (χ : IrreducibleCharacter k G) :
    Module.finrank k (χ.representation.IntertwiningMap (functionRegular (k := k))) =
      χ.dimension := by
  classical
  let := Fintype.ofFinite (G)
  apply Nat.cast_injective (R := k)
  rw [← coefficient_eq_finrank]
  change (Nat.card G : k)⁻¹ * ∑ g,
    (functionRegular (k := k)).character g * χ.val g⁻¹ = _
  simp only [functionRegular_character, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, inv_one]
  have hc : (Nat.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul, ← χ.representation_character]
  simp

open Classical in
omit [Fintype G] in
/-- The sum of irreducible characters weighted by their degrees is the regular delta. -/
theorem character_fourier_delta [Finite G] (g : G) :
    (∑ χ : IrreducibleCharacter k G, (χ.dimension : k) * χ.val g) =
      if g = 1 then (Nat.card G : k) else 0 := by
  classical
  let := Fintype.ofFinite (G)
  have he := congrFun (character_eq_sum_irreducibles
    (functionRegular (k := k) (G := G))) g
  simpa only [functionRegular_character, regular_multiplicity, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] using he.symm

end FiniteGeneralLinear
