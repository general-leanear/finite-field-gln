module

public import FiniteGeneralLinear.FiniteGroup.Characters.ClassSum

/-! # Convolution of central kernels and their representation scalars

These identities are the algebraic step in multiplicativity arguments:
convolution of kernels multiplies the corresponding operators, hence their
Schur scalars. Translation by a scalar group action gives the central sign.

## References

- Related convolution of class sums: Carmon2023, §2.1, Theorems
2.6–2.7 (Mackey/convolution
  framework); Math738Lectures, Chapter 5, “Non-abelian Gauss sums.”
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V : Type*} [Field k] [Group G] [Fintype G]
  [AddCommGroup V] [Module k V]

/-- Unnormalized group convolution, with summand `f x * g (x⁻¹ * h)` at `h`. -/
def groupConvolution (f g : G → k) (h : G) : k := ∑ x, f x * g (x⁻¹ * h)

theorem groupConvolution_classFunction (f g : G → k)
    (hf : ∀ h a, f (a * h * a⁻¹) = f h)
    (hg : ∀ h a, g (a * h * a⁻¹) = g h) (h a : G) :
    groupConvolution f g (a * h * a⁻¹) = groupConvolution f g h := by
  unfold groupConvolution
  rw [← Equiv.sum_comp (MulAut.conj a).toEquiv]
  apply Finset.sum_congr rfl
  intro x _
  change f (a * x * a⁻¹) * g ((a * x * a⁻¹)⁻¹ * (a * h * a⁻¹)) = _
  rw [hf, show (a * x * a⁻¹)⁻¹ * (a * h * a⁻¹) = a * (x⁻¹ * h) * a⁻¹ by group, hg]

theorem sum_representation_convolution (ρ : Representation k G V) (f g : G → k) :
    (∑ h, groupConvolution f g h • ρ h) = (∑ x, f x • ρ x) * (∑ y, g y • ρ y) := by
  calc
    _ = ∑ h, ∑ x, (f x * g (x⁻¹ * h)) • ρ h := by
      simp only [groupConvolution, Finset.sum_smul]
    _ = ∑ x, ∑ h, (f x * g (x⁻¹ * h)) • ρ h := Finset.sum_comm
    _ = ∑ x, ∑ y, (f x * g y) • ρ (x * y) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Equiv.sum_comp (Equiv.mulLeft x)
        (fun h => (f x * g (x⁻¹ * h)) • ρ h)]
      change (∑ y, (f x * g (x⁻¹ * (x * y))) • ρ (x * y)) = _
      simp only [inv_mul_cancel_left]
    _ = ∑ x, (f x • ρ x) * (∑ y, g y • ρ y) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← map_mul, mul_comm]
    _ = _ := by rw [Finset.sum_mul]

theorem classSum_convolution (ρ : Representation k G V) (f g : G → k)
    (hf : ∀ h a, f (a * h * a⁻¹) = f h)
    (hg : ∀ h a, g (a * h * a⁻¹) = g h) :
    classSum ρ (groupConvolution f g) (groupConvolution_classFunction f g hf hg) =
      classSum ρ f hf * classSum ρ g hg := by
  apply Representation.IntertwiningMap.ext
  exact sum_representation_convolution ρ f g

variable [Module.Finite k V] [IsAlgClosed k] [CharZero k]

theorem classSumScalar_convolution (ρ : Representation k G V) [Representation.IsIrreducible ρ]
    (f g : G → k) (hf : ∀ h a, f (a * h * a⁻¹) = f h)
    (hg : ∀ h a, g (a * h * a⁻¹) = g h) :
    classSumScalar ρ (groupConvolution f g) = classSumScalar ρ f * classSumScalar ρ g := by
  let := irreducible_nontrivial ρ
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h := classSum_convolution ρ f g hf hg
  rw [classSum_eq_scalar, classSum_eq_scalar, classSum_eq_scalar] at h
  have he := congrArg (fun A : ρ.IntertwiningMap ρ => A v) h
  have hone (w : V) : (1 : ρ.IntertwiningMap ρ) w = w := rfl
  apply smul_left_injective k hv
  simpa only [Representation.IntertwiningMap.smul_apply,
    Representation.IntertwiningMap.mul_apply, hone, smul_smul] using he

omit [IsAlgClosed k] [CharZero k] [Module.Finite k V] in
theorem classSumScalar_smul (ρ : Representation k G V) (f : G → k) (a : k) :
    classSumScalar ρ (a • f) = a * classSumScalar ρ f := by
  simp only [classSumScalar, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum]
  ring

omit [IsAlgClosed k] [CharZero k] [Module.Finite k V] in
/-- Translating the kernel by an element acting as a scalar multiplies its
character-sum scalar by the same scalar.
-/
theorem classSumScalar_translate (ρ : Representation k G V) (f : G → k) (z : G)
    (a : k) (hz : ρ z = a • 1) :
    classSumScalar ρ (fun h => f (z⁻¹ * h)) = a * classSumScalar ρ f := by
  have hc (h : G) : ρ.character (z * h) = a * ρ.character h := by
    simp only [Representation.character, map_mul, hz, smul_mul_assoc, one_mul,
      map_smul, smul_eq_mul]
  unfold classSumScalar
  rw [← Equiv.sum_comp (Equiv.mulLeft z)
    (fun h => f (z⁻¹ * h) * ρ.character h)]
  change (Module.finrank k V : k)⁻¹ * (∑ h, f (z⁻¹ * (z * h)) * ρ.character (z * h)) = _
  simp only [inv_mul_cancel_left, hc]
  have he (h : G) : f h * (a * ρ.character h) = a * (f h * ρ.character h) := by ring
  simp_rw [he]
  rw [← Finset.mul_sum]
  ring

end FiniteGeneralLinear
