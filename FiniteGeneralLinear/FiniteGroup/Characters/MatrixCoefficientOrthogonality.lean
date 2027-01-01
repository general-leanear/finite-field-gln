module

public import FiniteGeneralLinear.FiniteGroup.Constituents.Constituents
public import Mathlib.LinearAlgebra.Trace

/-!
# Schur averaging and matrix-coefficient orthogonality

The conjugation sum of an endomorphism of an irreducible representation
is scalar, with scalar determined by its trace. Applying this to a rank-one
map gives the finite matrix-coefficient identity used in the quadratic
Iwahori–Hecke relation.

## References

- Carmon2023, proof of Theorem 5.22, equation (5.8).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {K G V : Type*} [Field K]
  [Group G] [Fintype G] [AddCommGroup V] [Module K V]

/-- The unnormalized conjugation average of a linear endomorphism. -/
def conjugationSum (ρ : Representation K G V) (L : Module.End K V) :
    ρ.IntertwiningMap ρ where
  toLinearMap := ∑ g : G, ρ g * L * ρ g⁻¹
  isIntertwining' h := by
    change (∑ g : G, ρ g * L * ρ g⁻¹) * ρ h =
      ρ h * (∑ g : G, ρ g * L * ρ g⁻¹)
    rw [Finset.sum_mul, Finset.mul_sum]
    rw [← Equiv.sum_comp (Equiv.mulLeft h)
      (fun g => ρ g * L * ρ g⁻¹ * ρ h)]
    apply Finset.sum_congr rfl
    intro g _
    change ρ (h * g) * L * ρ (h * g)⁻¹ * ρ h = ρ h * (ρ g * L * ρ g⁻¹)
    simp only [mul_inv_rev, map_mul]
    calc
      (ρ h * ρ g * L * (ρ g⁻¹ * ρ h⁻¹)) * ρ h =
          ρ h * (ρ g * L * ρ g⁻¹) * (ρ h⁻¹ * ρ h) := by noncomm_ring
      _ = ρ h * (ρ g * L * ρ g⁻¹) := by
        rw [← map_mul, inv_mul_cancel, map_one, mul_one]

@[simp] theorem conjugationSum_toLinearMap (ρ : Representation K G V) (L : Module.End K V) :
    (conjugationSum ρ L).toLinearMap = ∑ g : G, ρ g * L * ρ g⁻¹ := rfl

variable [Module.Finite K V]

omit [Module.Finite K V] in
/-- Conjugation preserves the trace of each summand. -/
theorem trace_conjugationSum (ρ : Representation K G V) (L : Module.End K V) :
    LinearMap.trace K V (conjugationSum ρ L).toLinearMap =
      (Fintype.card G : K) * LinearMap.trace K V L := by
  have hterm (g : G) : LinearMap.trace K V (ρ g * L * ρ g⁻¹) =
      LinearMap.trace K V L := by
    rw [LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  simp only [conjugationSum_toLinearMap, map_sum, hterm, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

variable [CharZero K] [IsAlgClosed K]

/-- The scalar in Schur averaging is the group order times normalized trace. -/
theorem conjugationSum_eq_scalar (ρ : Representation K G V)
    [Representation.IsIrreducible ρ] (L : Module.End K V) :
    (conjugationSum ρ L).toLinearMap =
      ((Fintype.card G : K) / (Module.finrank K V : K) * LinearMap.trace K V L) • 1 := by
  let := irreducible_nontrivial ρ
  have hd : (Module.finrank K V : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos.ne')
  obtain ⟨a, ha⟩ := Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ) |>.surjective (conjugationSum ρ L)
  have he : (conjugationSum ρ L).toLinearMap = a • 1 := by
    exact congrArg Representation.IntertwiningMap.toLinearMap ha.symm
  have ht := congrArg (LinearMap.trace K V) he
  rw [trace_conjugationSum, map_smul, LinearMap.trace_one, smul_eq_mul] at ht
  have ha' : a = (Fintype.card G : K) / (Module.finrank K V : K) * LinearMap.trace K V L := by
    apply (mul_right_cancel₀ hd)
    calc
      a * (Module.finrank K V : K) =
          (Fintype.card G : K) * LinearMap.trace K V L := ht.symm
      _ = ((Fintype.card G : K) / (Module.finrank K V : K) * LinearMap.trace K V L) *
          (Module.finrank K V : K) := by field_simp
  rw [he, ha']

/-- Schur orthogonality in a form requiring no chosen basis or inner product. -/
theorem matrixCoefficient_orthogonality (ρ : Representation K G V)
    [Representation.IsIrreducible ρ] (φ ψ : Module.Dual K V) (v w : V) :
    ∑ g : G, φ (ρ g w) * ψ (ρ g⁻¹ v) =
      (Fintype.card G : K) / (Module.finrank K V : K) * φ v * ψ w := by
  have he := congrArg (fun A : Module.End K V => φ (A v))
    (conjugationSum_eq_scalar ρ (ψ.smulRight w))
  simp only [conjugationSum_toLinearMap, LinearMap.sum_apply, Module.End.mul_apply,
    LinearMap.smulRight_apply, map_sum, map_smul, LinearMap.trace_smulRight,
    LinearMap.smul_apply, Module.End.one_apply, smul_eq_mul] at he
  calc
    _ = ∑ g : G, ψ (ρ g⁻¹ v) * φ (ρ g w) :=
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    _ = ((Fintype.card G : K) / (Module.finrank K V : K) * ψ w) * φ v := he
    _ = _ := by ring

end FiniteGeneralLinear
