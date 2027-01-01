module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Invariant inner products for finite-group representations

Average a positive definite Hermitian form over the finite group, as in
Carmon--Zelingher, §2.3.1. Keeping the form explicit avoids imposing
a
second norm or topology on the representation space. Mathlib's inner
products are linear in the second argument.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

/-- A positive definite Hermitian form preserved by the representation. -/
structure InvariantInnerProduct (ρ : Representation ℂ G V) extends
    toInnerProductCore : InnerProductSpace.Core ℂ V where
  /-- The group action preserves the form. -/
  invariant (g : G) (v w : V) : inner (ρ g v) (ρ g w) = inner v w

/-- Restrict an invariant inner product along a group homomorphism. -/
def InvariantInnerProduct.comp {K : Type*} [Group K]
    {ρ : Representation ℂ G V} (B : InvariantInnerProduct ρ) (p : K →* G) :
    InvariantInnerProduct (ρ.comp p) :=
  { B.toInnerProductCore with invariant := fun g => B.invariant (p g) }

/-- Average the coordinate inner product over the group to obtain an invariant inner product.

Reference: CarmonZelingher2026, §2.3.1 (choice of invariant inner
product).
-/
def invariantInnerProduct [Finite G] [Module.Finite ℂ V]
    (ρ : Representation ℂ G V) : InvariantInnerProduct ρ := by
  classical
  let := Fintype.ofFinite G
  let e : V ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ V)) :=
    (Module.finBasis ℂ V).equivFun.trans (EuclideanSpace.equiv _ ℂ).toLinearEquiv.symm
  refine
    { inner := fun v w => ∑ g : G, inner ℂ (e (ρ g v)) (e (ρ g w))
      conj_inner_symm := ?_
      re_inner_nonneg := ?_
      add_left := ?_
      smul_left := ?_
      definite := ?_
      invariant := ?_ }
  · intro v w
    simp only [map_sum, inner_conj_symm]
  · intro v
    rw [map_sum]
    exact Finset.sum_nonneg (fun _ _ => inner_self_nonneg)
  · intro v w z
    simp only [map_add, inner_add_left, Finset.sum_add_distrib]
  · intro v w z
    simp only [map_smul, inner_smul_left, Finset.mul_sum]
  · intro v hv
    have hz : ∑ g : G, (inner ℂ (e (ρ g v)) (e (ρ g v))).re = 0 := by
      have h := congrArg Complex.re hv
      rw [show (∑ g : G, inner ℂ (e (ρ g v)) (e (ρ g v))).re =
        ∑ g : G, (inner ℂ (e (ρ g v)) (e (ρ g v))).re from
          map_sum Complex.reAddGroupHom _ _, Complex.zero_re] at h
      exact h
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun (g : G) (_ : g ∈ Finset.univ) =>
        inner_self_nonneg (𝕜 := ℂ) (x := e (ρ g v)))).mp hz 1 (Finset.mem_univ 1)
    rw [inner_self_re_eq_norm, norm_eq_zero, inner_self_eq_zero] at h1
    apply e.injective
    simpa only [map_one, Module.End.one_apply, map_zero] using h1
  · intro h v w
    simp only [← Module.End.mul_apply, ← map_mul]
    exact Equiv.sum_comp (Equiv.mulRight h)
      (fun g => inner ℂ (e (ρ g v)) (e (ρ g w)))

end FiniteGeneralLinear
