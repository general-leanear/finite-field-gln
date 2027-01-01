module

public import FiniteGeneralLinear.Modular.Jacquet.ModularCuspidalIntersections
public import FiniteGeneralLinear.Modular.CuspidalData.ModularCuspidalNormalization

/-!
# Split-block exclusion for ordered modular cuspidal data

Normalize the original ordered block coordinates and transport the fixed
tensor through the actual tensor equivalence. The intersection with a
conjugate unipotent radical becomes the standard parabolic intersection for
the transformed relative-position matrix. The cuspidal row criterion then
forces every normalized block to occupy just one Bruhat-table cell.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.ModularCuspidalData

variable {F k : Type*} [Field F] [Field k] {n : ℕ} (D : ModularCuspidalData F k n)

/-- For the actual ordered block coordinates of modular cuspidal data,
a nonzero parabolic-unipotent intersection fixed vector forces unsplit
cuspidal rows after the canonical normalization. -/
theorem exists_unsplit_bruhat_table_of_fixed (ν : Composition n) (g : GeneralLinear n F)
    (v : PiTensorProduct k (fun i => (D.factors i).representative)) (hv : v ≠ 0)
    (hfix : v ∈ Representation.invariants
      (((externalTensorFamily D.factor).comp D.blocks.projection).comp
        (coindMackeyIntersection D.blocks.parabolic.subtype (unipotentRadical ν) g).subtype)) :
    ∃ A : ParameterMatrix D.composition ν,
      (permutationMatrix (F := F) D.blocks.normalization.permutation)⁻¹ * g ∈
        DoubleCoset.doubleCoset A.representative
          (parabolic (F := F) D.composition) (parabolic (F := F) ν) ∧
      ∀ i, ∃! j, 0 < A i j := by
  let N := D.blocks.normalization
  let w := permutationMatrix (F := F) N.permutation
  let e := D.normalizedTensorEquiv
  have hev : e v ≠ 0 := by
    intro h
    apply hv
    apply e.toLinearEquiv.injective
    change e v = e 0
    rw [h, map_zero]
  have hnorm : e v ∈ Representation.invariants
      (((externalTensorFamily D.normalizedFactors).comp (leviProjection D.composition)).comp
        (coindMackeyIntersection (parabolic (F := F) D.composition).subtype
          (unipotentRadical ν) (w⁻¹ * g)).subtype) := by
    intro u
    let q := N.parabolicEquiv u.val
    have hq : q ∈ coindMackeyIntersection D.blocks.parabolic.subtype (unipotentRadical ν) g := by
      change g⁻¹ * (w * u.val.val * w⁻¹) * g ∈ unipotentRadical ν
      have he : g⁻¹ * (w * u.val.val * w⁻¹) * g =
          (w⁻¹ * g)⁻¹ * u.val.val * (w⁻¹ * g) := by group
      rw [he]
      exact u.property
    have hvq := hfix ⟨q, hq⟩
    change externalTensorFamily D.factor (D.blocks.projection (N.parabolicEquiv u.val)) v = v at hvq
    rw [N.projection_parabolicEquiv] at hvq
    have he := LinearMap.congr_fun (e.isIntertwining' (leviProjection D.composition u.val)) v
    change e (externalTensorFamily D.factor
      (N.leviEquiv (leviProjection D.composition u.val)) v) =
      externalTensorFamily D.normalizedFactors (leviProjection D.composition u.val) (e v) at he
    rw [hvq] at he
    exact he.symm
  exact exists_unsplit_bruhat_table_of_cuspidal_fixed D.composition ν
    D.normalizedFactors D.normalized_cuspidal (w⁻¹ * g) (e v) hev hnorm

end FiniteGeneralLinear.ModularCuspidalData
