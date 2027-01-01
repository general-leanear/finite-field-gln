module

public import FiniteGeneralLinear.LinearAlgebra.PowerBasisPairing
public import Mathlib.Algebra.Module.PID
public import Mathlib.Algebra.Polynomial.Module.FiniteDimensional

/-!
# Every endomorphism is self-adjoint for a perfect bilinear form

Apply the structure theorem over `K[X]` and use the multiplication pairing on
each cyclic polynomial quotient. No separability or algebraic closure is needed.

## References

- Related linear-algebra argument for induction commutativity:
Carmon2023, Chapter 3, Proposition
  3.4.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open Polynomial
open LinearMap (BilinForm)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- A finite product of perfect pairings is perfect. -/
theorem nondegenerate_sum_pairings {ι : Type*} [Fintype ι]
    {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (B : ∀ i, BilinForm K (W i)) (hB : ∀ i, (B i).Nondegenerate) :
    (∑ i, (B i).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)).Nondegenerate := by
  classical
  constructor
  · intro x hx
    funext i
    apply (hB i).1
    intro y
    have h : ∑ j, B j (x j) (Pi.single i y j) = 0 := by
      simpa using hx (Pi.single i y)
    rw [Finset.sum_eq_single i] at h
    · simpa using h
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  · intro y hy
    funext i
    apply (hB i).2
    intro x
    have h : ∑ j, B j (Pi.single i x j) (y j) = 0 := by
      simpa using hy (Pi.single i x)
    rw [Finset.sum_eq_single i] at h
    · simpa using h
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp

/-- A linear endomorphism admits a nondegenerate self-adjointness pairing. -/
theorem exists_nondegenerate_endomorphism_pairing (T : V →ₗ[K] V) :
    ∃ B : BilinForm K V, B.Nondegenerate ∧ ∀ x y, B (T x) y = B x (T y) := by
  classical
  obtain ⟨ι, hι, p, hp, e, ⟨u⟩⟩ :=
    Module.equiv_directSum_of_isTorsion
      (Module.AEval.isTorsion_of_finiteDimensional K V T)
  let Q := fun i => K[X] ⧸ (Ideal.span {p i ^ e i} : Ideal K[X])
  let u' : Module.AEval K V T ≃ₗ[K[X]] (∀ i, Q i) :=
    u.trans DFinsupp.linearEquivFunOnFintype
  let E : V ≃ₗ[K] (∀ i, Q i) :=
    (Module.AEval.of K V T).trans (u'.restrictScalars K)
  let B : ∀ i, BilinForm K (Q i) := fun i =>
    powerBasisPairing (AdjoinRoot.powerBasis (pow_ne_zero (e i) (hp i).ne_zero))
  let C : BilinForm K (∀ i, Q i) :=
    ∑ i, (B i).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)
  have hC : C.Nondegenerate :=
    nondegenerate_sum_pairings B (fun i => powerBasisPairing_nondegenerate _)
  refine ⟨BilinForm.congr E.symm C, hC.congr E.symm, ?_⟩
  have hE (x : V) : E (T x) = (X : K[X]) • E x := by
    change u' (Module.AEval.of K V T (T x)) = (X : K[X]) • u' (Module.AEval.of K V T x)
    exact (congrArg u' (Module.AEval.X_smul_of (R := K) T x)).symm.trans (u'.map_smul X _)
  intro x y
  change C (E (T x)) (E y) = C (E x) (E (T y))
  rw [hE, hE]
  simp only [C, LinearMap.sum_apply, LinearMap.compl₁₂_apply, LinearMap.proj_apply,
    Pi.smul_apply]
  change (∑ i, B i ((X : K[X]) • E x i) (E y i)) =
    ∑ i, B i (E x i) ((X : K[X]) • E y i)
  apply Finset.sum_congr rfl
  intro i _
  change B i ((Ideal.Quotient.mk _ X : Q i) * E x i) (E y i) =
    B i (E x i) ((Ideal.Quotient.mk _ X : Q i) * E y i)
  exact powerBasisPairing_balanced _ _ _ _

end FiniteGeneralLinear
