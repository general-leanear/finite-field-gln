module

public import FiniteGeneralLinear.FiniteGroup.Constituents.IrreducibleEmbeddings
public import Mathlib.RepresentationTheory.Character

/-!
# Central operators from class functions

The weighted sum of a representation against a class function is an
intertwining operator. Schur's lemma makes it scalar on an irreducible, with
scalar given by the character sum divided by the dimension.

## References

- Related class-sum and Gauss-sum construction: Math738Lectures, Chapter 5, “Non-abelian Gauss
  sums”; Carmon2023, §2.1, character theory preliminaries.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V : Type*} [Field k] [Group G] [Fintype G]
  [AddCommGroup V] [Module k V]

/-- A class function acts centrally on every representation. -/
def classSum (ρ : Representation k G V) (f : G → k)
    (hf : ∀ g h, f (h * g * h⁻¹) = f g) : ρ.IntertwiningMap ρ where
  toLinearMap := ∑ g, f g • ρ g
  isIntertwining' h := by
    change (∑ g, f g • ρ g) * ρ h = ρ h * (∑ g, f g • ρ g)
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul]
    calc
      ∑ g, f g • ρ (g * h) =
          ∑ g, f (h * g * h⁻¹) • ρ ((h * g * h⁻¹) * h) :=
        (Equiv.sum_comp (MulAut.conj h).toEquiv (fun g => f g • ρ (g * h))).symm
      _ = ∑ g, f g • ρ (h * g) := by simp only [hf, inv_mul_cancel_right]

/-- The class-sum operator acts by the weighted sum of the representation operators. -/
@[simp]
theorem classSum_apply (ρ : Representation k G V) (f : G → k) (hf) (v : V) :
    classSum ρ f hf v = ∑ g, f g • ρ g v := by
  simp [classSum]

/-- A class sum acts by a scalar on an irreducible finite-dimensional representation over an
algebraically closed field, in any characteristic. -/
theorem classSum_scalar_exists [Module.Finite k V] [IsAlgClosed k]
    (ρ : Representation k G V) [Representation.IsIrreducible ρ]
    (f : G → k) (hf : ∀ g h, f (h * g * h⁻¹) = f g) :
    ∃ c : k, (classSum ρ f hf).toLinearMap = c • (1 : Module.End k V) := by
  obtain ⟨c, hc⟩ := Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ) |>.surjective (classSum ρ f hf)
  refine ⟨c, ?_⟩
  exact congrArg Representation.IntertwiningMap.toLinearMap hc.symm

variable [Module.Finite k V] [IsAlgClosed k] [CharZero k]

/-- The scalar by which a class function acts on an irreducible representation. -/
def classSumScalar (ρ : Representation k G V) (f : G → k) : k :=
  (Module.finrank k V : k)⁻¹ * ∑ g, f g * ρ.character g

omit [CharZero k] in
/-- Schur's lemma and the trace compute the central operator when the representation's
dimension is nonzero in the coefficient field. -/
theorem classSum_eq_scalar_of_finrank_ne_zero (ρ : Representation k G V)
    [Representation.IsIrreducible ρ] (f : G → k)
    (hf : ∀ g h, f (h * g * h⁻¹) = f g) (hd : (Module.finrank k V : k) ≠ 0) :
    classSum ρ f hf = classSumScalar ρ f • 1 := by
  obtain ⟨c, hc⟩ := classSum_scalar_exists ρ f hf
  have ht := congrArg (LinearMap.trace k V) hc
  have htrace : c * (Module.finrank k V : k) = ∑ g, f g * ρ.character g := by
    simpa [classSum, Representation.character] using ht.symm
  have he : classSumScalar ρ f = c := by
    unfold classSumScalar
    rw [← htrace]
    field_simp [hd]
  rw [he]
  apply Representation.IntertwiningMap.ext
  exact hc

/-- Schur's lemma and the trace compute the central operator exactly in characteristic zero. -/
theorem classSum_eq_scalar (ρ : Representation k G V) [Representation.IsIrreducible ρ]
    (f : G → k) (hf : ∀ g h, f (h * g * h⁻¹) = f g) :
    classSum ρ f hf = classSumScalar ρ f • 1 := by
  let := irreducible_nontrivial ρ
  exact classSum_eq_scalar_of_finrank_ne_zero ρ f hf
    (Nat.cast_ne_zero.mpr (Module.finrank_pos.ne'))

end FiniteGeneralLinear
