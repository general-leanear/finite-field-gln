module

public import FiniteGeneralLinear.FiniteGroup.Mackey.Mackey

/-! # Averaged intertwining operators between induced representations

The construction sums over the target subgroup. Dividing by the order of the
intersection with the conjugated source subgroup gives the usual double-coset
normalization. Evaluation on a delta section proves nonvanishing whenever the
map on the inducing spaces is nonzero and compatible on the intersection.

## References

- Carmon2023, §2.1, Theorems 2.5–2.7 (Frobenius reciprocity and
Mackey theory); Theorem 3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (H K : Subgroup G)
  (ρ : Representation k H V) (τ : Representation k K W)

/-- The part of the target subgroup conjugated into the source subgroup. -/
def intertwinerIntersection (w : G) : Subgroup K :=
  H.comap ((MulAut.conj w).toMonoidHom.comp K.subtype)

@[simp] theorem mem_intertwinerIntersection (w : G) (a : K) :
    a ∈ intertwinerIntersection H K w ↔ w * a.val * w⁻¹ ∈ H := Iff.rfl

/-- Conjugation maps the intersection to the source subgroup. -/
def intertwinerIntersectionSource (w : G) : intertwinerIntersection H K w →* H :=
  (((MulAut.conj w).toMonoidHom.comp K.subtype).comp
    (intertwinerIntersection H K w).subtype).codRestrict H (fun a => a.property)

variable [Fintype K]

/-- Averaging a translated linear map gives an equivariant map of inductions. -/
def inductionAverage (w : G) (L : V →ₗ[k] W) :
    (induced H ρ).IntertwiningMap (induced K τ) where
  toLinearMap := {
    toFun f := ⟨fun g => ∑ a : K, τ a⁻¹ (L (f.val (w * a.val * g))), by
      intro b g
      change (∑ a : K, τ a⁻¹ (L (f.val (w * a.val * (b.val * g))))) =
        τ b (∑ a : K, τ a⁻¹ (L (f.val (w * a.val * g))))
      rw [map_sum, ← Equiv.sum_comp (Equiv.mulRight b⁻¹)]
      apply Finset.sum_congr rfl
      intro a _
      simp [mul_assoc]⟩
    map_add' f g := by
      apply Subtype.ext
      funext x
      simp [map_add, Finset.sum_add_distrib]
    map_smul' c f := by
      apply Subtype.ext
      funext x
      simp [map_smul, Finset.smul_sum] }
  isIntertwining' g := by
    ext f x
    change (∑ a : K, τ a⁻¹ (L (f.val (w * a.val * x * g)))) =
      ∑ a : K, τ a⁻¹ (L (f.val (w * a.val * (x * g))))
    simp only [mul_assoc]

@[simp] theorem inductionAverage_apply (w : G) (L : V →ₗ[k] W)
    (f : InducedSpace H ρ) (g : G) :
    (inductionAverage H K ρ τ w L f).val g =
      ∑ a : K, τ a⁻¹ (L (f.val (w * a.val * g))) := rfl

/-- The double-coset normalization counts each contributing coset once. -/
def inductionIntertwiner (w : G) (L : V →ₗ[k] W) :
    (induced H ρ).IntertwiningMap (induced K τ) :=
  (Nat.card (intertwinerIntersection H K w) : k)⁻¹ • inductionAverage H K ρ τ w L

@[simp] theorem inductionIntertwiner_apply (w : G) (L : V →ₗ[k] W)
    (f : InducedSpace H ρ) (g : G) :
    (inductionIntertwiner H K ρ τ w L f).val g =
      (Nat.card (intertwinerIntersection H K w) : k)⁻¹ •
        ∑ a : K, τ a⁻¹ (L (f.val (w * a.val * g))) := rfl

open Classical in
/-- A delta section detects the inducing map with exactly the intersection multiplicity. -/
theorem inductionAverage_delta (w : G) (L : V →ₗ[k] W)
    (hL : ∀ a : intertwinerIntersection H K w, ∀ v,
      L (ρ (intertwinerIntersectionSource H K w a) v) = τ a.val (L v)) (v : V) :
    (inductionAverage H K ρ τ w L (inductionDelta ρ v)).val w⁻¹ =
      (Nat.card (intertwinerIntersection H K w) : k) • L v := by
  rw [inductionAverage_apply]
  have he (a : K) : τ a⁻¹ (L ((inductionDelta ρ v).val (w * a.val * w⁻¹))) =
      if a ∈ intertwinerIntersection H K w then L v else 0 := by
    by_cases ha : a ∈ intertwinerIntersection H K w
    · rw [ite_eq_left ha]
      rw [show (inductionDelta ρ v).val (w * a.val * w⁻¹) =
          ρ (intertwinerIntersectionSource H K w ⟨a, ha⟩) v from
        inductionDelta_apply_mem ρ v (intertwinerIntersectionSource H K w ⟨a, ha⟩), hL]
      rw [← Module.End.mul_apply, ← τ.map_mul, inv_mul_cancel, τ.map_one]
      rfl
    · have ha' : w * a.val * w⁻¹ ∉ H := ha
      rw [ite_eq_right ha, inductionDelta_apply_not_mem ρ v _ ha', map_zero, map_zero]
  simp_rw [he]
  rw [Finset.sum_ite]
  simp only [Finset.sum_const, smul_zero, add_zero]
  rw [← Fintype.card_subtype, ← Nat.cast_smul_eq_nsmul k, Nat.card_eq_fintype_card]

variable [CharZero k]

open Classical in
/-- Evaluation on the delta section fixes the normalization of the intertwiner. -/
theorem inductionIntertwiner_delta (w : G) (L : V →ₗ[k] W)
    (hL : ∀ a : intertwinerIntersection H K w, ∀ v,
      L (ρ (intertwinerIntersectionSource H K w a) v) = τ a.val (L v)) (v : V) :
    (inductionIntertwiner H K ρ τ w L (inductionDelta ρ v)).val w⁻¹ = L v := by
  change (Nat.card (intertwinerIntersection H K w) : k)⁻¹ •
    (inductionAverage H K ρ τ w L (inductionDelta ρ v)).val w⁻¹ = _
  rw [inductionAverage_delta H K ρ τ w L hL, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.card_pos.ne')), one_smul]

theorem inductionIntertwiner_ne_zero (w : G) (L : V →ₗ[k] W)
    (hL : ∀ a : intertwinerIntersection H K w, ∀ v,
      L (ρ (intertwinerIntersectionSource H K w a) v) = τ a.val (L v))
    (h : L ≠ 0) : inductionIntertwiner H K ρ τ w L ≠ 0 := by
  intro he
  apply h
  ext v
  have hh := inductionIntertwiner_delta H K ρ τ w L hL v
  rw [he] at hh
  exact hh.symm

end FiniteGeneralLinear
