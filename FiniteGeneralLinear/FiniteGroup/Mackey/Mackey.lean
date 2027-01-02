module

public import FiniteGeneralLinear.FiniteGroup.Induction.Induction
public import Mathlib.Tactic

/-!
# Equivariant kernels (§2.1)

The kernels in Theorem 2.7 and the compatibility condition of Remark 2.8.
Convolution is written as a sum over the whole group divided by `|H|`;
this avoids choosing coset representatives.

## References

- Carmon2023, §2.1, Theorems 2.6–2.7 (Mackey decomposition) and
Remark 2.8 (stabilizer action);
  Math738Lectures, Chapter 2, “Harmonic analysis for finite groups.”
-/

@[expose] public section

namespace FiniteGeneralLinear

open scoped BigOperators

variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {H K : Subgroup G}

/-- The space of operator-valued functions in Theorem 2.7. -/
def MackeyKernel (ρ : Representation k H V) (τ : Representation k K W) :
    Submodule k (G → V →ₗ[k] W) where
  carrier := {T | ∀ (a : K) (b : H) (g : G),
    T (a * g * b) = τ a ∘ₗ T g ∘ₗ ρ b}
  zero_mem' := by simp
  add_mem' := by
    intro T S hT hS a b g
    simp only [Pi.add_apply, hT a b g, hS a b g,
      LinearMap.comp_add, LinearMap.add_comp]
  smul_mem' := by
    intro r T hT a b g
    simp only [Pi.smul_apply, hT a b g, LinearMap.comp_smul, LinearMap.smul_comp]

namespace MackeyKernel

variable {ρ : Representation k H V} {τ : Representation k K W}

theorem left_covariance (T : MackeyKernel ρ τ) (a : K) (g : G) :
    T.val (a * g) = τ a ∘ₗ T.val g := by
  simpa [Module.End.one_eq_id] using T.property a 1 g

theorem right_covariance (T : MackeyKernel ρ τ) (b : H) (g : G) :
    T.val (g * b) = T.val g ∘ₗ ρ b := by
  simpa [Module.End.one_eq_id] using T.property 1 b g

/-- Remark 2.8: evaluation intertwines the two actions on a double-coset stabilizer. -/
theorem stabilizer_relation (T : MackeyKernel ρ τ) (a : K) (b : H) (g : G)
    (h : (a : G) * g = g * b) : τ a ∘ₗ T.val g = T.val g ∘ₗ ρ b := by
  rw [← MackeyKernel.left_covariance T, h, MackeyKernel.right_covariance T]

end MackeyKernel

/-- The function supported on `H` associated to a vector of the inducing representation. -/
noncomputable def inductionDelta (ρ : Representation k H V) : V →ₗ[k] InducedSpace H ρ := by
  classical
  refine
    { toFun := fun v => ⟨fun g => if hg : g ∈ H then ρ ⟨g, hg⟩ v else 0, ?_⟩
      map_add' := ?_
      map_smul' := ?_ }
  · intro h g
    dsimp only
    change (if hhg : (h : G) * g ∈ H then ρ ⟨(h : G) * g, hhg⟩ v else 0) = _
    by_cases hg : g ∈ H
    · rw [dite_eq_left (H.mul_mem h.property hg), dite_eq_left hg]
      exact congrArg (fun f : V →ₗ[k] V => f v) (ρ.map_mul h ⟨g, hg⟩)
    · have hhg : (h : G) * g ∉ H := fun hhg => hg ((H.mul_mem_cancel_left h.property).mp hhg)
      simp [hg, hhg]
  · intro v w
    apply Subtype.ext
    funext g
    dsimp only
    split_ifs with hg <;> simp [hg]
  · intro r v
    apply Subtype.ext
    funext g
    dsimp only
    split_ifs with hg <;> simp [hg]

@[simp]
theorem inductionDelta_apply_mem (ρ : Representation k H V) (v : V) (h : H) :
    (inductionDelta ρ v).val h = ρ h v := by simp [inductionDelta]

@[simp]
theorem inductionDelta_apply_not_mem (ρ : Representation k H V) (v : V) (g : G)
    (hg : g ∉ H) : (inductionDelta ρ v).val g = 0 := by simp [inductionDelta, hg]

theorem inductionDelta_translate (ρ : Representation k H V) (h : H) (v : V) :
    inductionDelta ρ (ρ h v) = induced H ρ h (inductionDelta ρ v) := by
  classical
  apply Subtype.ext
  funext g
  change (inductionDelta ρ (ρ h v)).val g = (inductionDelta ρ v).val (g * h)
  by_cases hg : g ∈ H
  · rw [show (inductionDelta ρ (ρ h v)).val g = ρ ⟨g, hg⟩ (ρ h v) from
      inductionDelta_apply_mem ρ (ρ h v) ⟨g, hg⟩]
    rw [show (inductionDelta ρ v).val (g * h) = ρ (⟨g, hg⟩ * h) v from
      inductionDelta_apply_mem ρ v (⟨g, hg⟩ * h)]
    simp
  · have hgh : g * (h : G) ∉ H := fun hh => hg ((H.mul_mem_cancel_right h.property).mp hh)
    simp [inductionDelta_apply_not_mem, hg, hgh]

/-- Extract the kernel of an intertwining operator by evaluating translated delta functions. -/
noncomputable def kernelOfIntertwiner (ρ : Representation k H V) (τ : Representation k K W)
    (A : (induced H ρ).IntertwiningMap (induced K τ)) : MackeyKernel ρ τ := by
  refine ⟨fun g => (LinearMap.proj g) ∘ₗ (InducedSpace K τ).subtype ∘ₗ
    A.toLinearMap ∘ₗ inductionDelta ρ, ?_⟩
  intro a b g
  ext v
  change (A (inductionDelta ρ v)).val (a * g * b) =
    τ a ((A (inductionDelta ρ (ρ b v))).val g)
  rw [inductionDelta_translate, A.isIntertwining]
  change (A (inductionDelta ρ v)).val (a * g * b) =
    τ a ((A (inductionDelta ρ v)).val (g * b))
  rw [mul_assoc]
  exact (A (inductionDelta ρ v)).property a (g * b)

section Finite

variable [Fintype G] [Fintype H] [CharZero k]

/-- Convolution by an equivariant kernel gives an intertwining operator. -/
noncomputable def kernelConvolution (ρ : Representation k H V) (τ : Representation k K W)
    (T : MackeyKernel ρ τ) : (induced H ρ).IntertwiningMap (induced K τ) := by
  classical
  refine
    { toLinearMap :=
        { toFun := fun f => ⟨fun g => (Fintype.card H : k)⁻¹ •
            ∑ x : G, T.val x (f.val (x⁻¹ * g)), ?_⟩
          map_add' := ?_
          map_smul' := ?_ }
      isIntertwining' := ?_ }
  · intro a g
    change (Fintype.card H : k)⁻¹ • ∑ x, T.val x (f.val (x⁻¹ * ((a : G) * g))) =
      τ a ((Fintype.card H : k)⁻¹ • ∑ x, T.val x (f.val (x⁻¹ * g)))
    rw [map_smul, map_sum]
    congr 1
    rw [← Equiv.sum_comp (Equiv.mulLeft (a : G))
      (fun x => T.val x (f.val (x⁻¹ * ((a : G) * g))))]
    apply Finset.sum_congr rfl
    intro x _
    change T.val ((a : G) * x) (f.val (((a : G) * x)⁻¹ * ((a : G) * g))) = _
    rw [MackeyKernel.left_covariance T]
    simp [mul_assoc]
  · intro f f'
    apply Subtype.ext
    funext g
    simp [map_add, Finset.sum_add_distrib, smul_add]
  · intro r f
    apply Subtype.ext
    funext g
    simp [map_smul, Finset.smul_sum, smul_comm r]
  · intro g
    ext f x
    change (Fintype.card H : k)⁻¹ • ∑ y, T.val y (f.val (y⁻¹ * x * g)) =
      (Fintype.card H : k)⁻¹ • ∑ y, T.val y (f.val (y⁻¹ * (x * g)))
    simp [mul_assoc]

omit [CharZero k] in
@[simp]
theorem kernelConvolution_apply (ρ : Representation k H V) (τ : Representation k K W)
    (T : MackeyKernel ρ τ) (f : InducedSpace H ρ) (g : G) :
    (kernelConvolution ρ τ T f).val g =
      (Fintype.card H : k)⁻¹ • ∑ x : G, T.val x (f.val (x⁻¹ * g)) := rfl

omit [CharZero k] in
/-- Translates of delta functions span the induction space. -/
theorem induction_reconstruction (ρ : Representation k H V) (f : InducedSpace H ρ) :
    ∑ x : G, induced H ρ x⁻¹ (inductionDelta ρ (f.val x)) =
      (Fintype.card H : k) • f := by
  classical
  apply Subtype.ext
  funext g
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply]
  change (∑ x : G, (inductionDelta ρ (f.val x)).val (g * x⁻¹)) =
    (Fintype.card H : k) • f.val g
  rw [← Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulRight g))
    (fun x => (inductionDelta ρ (f.val x)).val (g * x⁻¹))]
  have hterm (x : G) :
      (inductionDelta ρ (f.val (x⁻¹ * g))).val (g * (x⁻¹ * g)⁻¹) =
        if x ∈ H then f.val g else 0 := by
    have he : g * (x⁻¹ * g)⁻¹ = x := by group
    rw [he]
    by_cases hx : x ∈ H
    · rw [ite_eq_left hx, show (inductionDelta ρ (f.val (x⁻¹ * g))).val x =
          ρ ⟨x, hx⟩ (f.val (x⁻¹ * g)) from inductionDelta_apply_mem ρ _ ⟨x, hx⟩]
      simpa using (f.property ⟨x, hx⟩ (x⁻¹ * g)).symm
    · simp [hx, inductionDelta_apply_not_mem]
  change (∑ x : G, (inductionDelta ρ (f.val (x⁻¹ * g))).val (g * (x⁻¹ * g)⁻¹)) = _
  simp_rw [hterm]
  simp [Finset.sum_ite, ← Fintype.card_subtype, Nat.cast_smul_eq_nsmul]

/-- The kernel obtained from convolution is the original kernel. -/
theorem kernelOfIntertwiner_convolution (ρ : Representation k H V) (τ : Representation k K W)
    (T : MackeyKernel ρ τ) : kernelOfIntertwiner ρ τ (kernelConvolution ρ τ T) = T := by
  classical
  apply Subtype.ext
  funext g
  apply LinearMap.ext
  intro v
  change (kernelConvolution ρ τ T (inductionDelta ρ v)).val g = T.val g v
  rw [kernelConvolution_apply]
  rw [← Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulLeft g))
    (fun x => T.val x ((inductionDelta ρ v).val (x⁻¹ * g)))]
  have hterm (x : G) :
      T.val (g * x⁻¹) ((inductionDelta ρ v).val ((g * x⁻¹)⁻¹ * g)) =
        if x ∈ H then T.val g v else 0 := by
    have he : (g * x⁻¹)⁻¹ * g = x := by group
    rw [he]
    by_cases hx : x ∈ H
    · rw [ite_eq_left hx, show (inductionDelta ρ v).val x = ρ ⟨x, hx⟩ v from
          inductionDelta_apply_mem ρ v ⟨x, hx⟩]
      rw [show T.val (g * x⁻¹) = T.val g ∘ₗ ρ (⟨x, hx⟩ : H)⁻¹ from
        MackeyKernel.right_covariance T (⟨x, hx⟩ : H)⁻¹ g]
      simp
    · simp [hx, inductionDelta_apply_not_mem]
  change (Fintype.card H : k)⁻¹ •
    (∑ x : G, T.val (g * x⁻¹) ((inductionDelta ρ v).val ((g * x⁻¹)⁻¹ * g))) = _
  simp_rw [hterm]
  have hcard : (Fintype.card H : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Finset.sum_ite, Finset.sum_const, ← Fintype.card_subtype]
  rw [← Nat.cast_smul_eq_nsmul k]
  simp [smul_smul, hcard]

omit [Fintype G] [Fintype H] in
/-- Kernels determine intertwining operators. -/
theorem kernelOfIntertwiner_injective [Finite G] [Finite H]
    (ρ : Representation k H V) (τ : Representation k K W) :
    Function.Injective (kernelOfIntertwiner ρ τ) := by
  let := Fintype.ofFinite G
  let := Fintype.ofFinite H
  intro A B h
  have hdelta (v : V) : A (inductionDelta ρ v) = B (inductionDelta ρ v) := by
    apply Subtype.ext
    funext g
    exact congrArg (fun T : MackeyKernel ρ τ => T.val g v) h
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  have hgen : A (∑ x : G, induced H ρ x⁻¹ (inductionDelta ρ (f.val x))) =
      B (∑ x : G, induced H ρ x⁻¹ (inductionDelta ρ (f.val x))) := by
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [A.isIntertwining, B.isIntertwining, hdelta]
  rw [induction_reconstruction, map_smul, map_smul] at hgen
  have hcard : (Fintype.card H : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact smul_right_injective _ hcard hgen

/-- Theorem 2.7: the geometric Mackey isomorphism of vector spaces. -/
noncomputable def mackeyGeometric (ρ : Representation k H V) (τ : Representation k K W) :
    (induced H ρ).IntertwiningMap (induced K τ) ≃ₗ[k] MackeyKernel ρ τ :=
  LinearEquiv.ofBijective
    { toFun := kernelOfIntertwiner ρ τ
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    ⟨kernelOfIntertwiner_injective ρ τ,
      fun T => ⟨kernelConvolution ρ τ T, kernelOfIntertwiner_convolution ρ τ T⟩⟩

end Finite

end FiniteGeneralLinear
