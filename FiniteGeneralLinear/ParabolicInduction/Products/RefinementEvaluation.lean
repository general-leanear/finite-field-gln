module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.BlockRefinement
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorProduct
public import FiniteGeneralLinear.FiniteGroup.Induction.InductionCovarianceMap

/-! # Canonical evaluation under parabolic induction in stages

Flattening nested induction evaluates each inner induced function at the
identity. This explicit map is independent of the choice of an isomorphism
between the two representation models.

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.BlockDecomposition

open scoped TensorProduct

variable {n : ℕ} {F k : Type*} [Field F] [Field k]
  (D : BlockDecomposition n) (E : ∀ i, BlockDecomposition (D.size i))
  {W : Fin D.length → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  (σ : ∀ i, Representation k ((E i).Levi (F := F)) (W i))

/-- The tensor product of evaluation at the identity in every coarse block. -/
def refinementEvaluation :
    (⨂[k] i, InducedSpace (E i).parabolic ((σ i).comp (E i).projection)) →ₗ[k]
      (⨂[k] i, W i) :=
  PiTensorProduct.map (fun i => inducedEvaluation (E i).parabolic
    ((σ i).comp (E i).projection) 1)

theorem refinementEvaluation_covariance (p : (D.refine E).parabolic (F := F))
    (v : ⨂[k] i, InducedSpace (E i).parabolic ((σ i).comp (E i).projection)) :
    refinementEvaluation D E σ
        (externalTensorFamily (fun i => (E i).induction (σ i))
          (D.projection (Subgroup.inclusion (D.refine_parabolic_le E) p)) v) =
      externalTensorFamily σ
        (D.refinementLeviEquiv E ((D.refine E).projection p))
        (refinementEvaluation D E σ v) := by
  rw [D.refinement_projection]
  induction v using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    simp only [map_smul]
    congr 1
    change PiTensorProduct.map _ (PiTensorProduct.map _ (PiTensorProduct.tprod k f)) =
      PiTensorProduct.map _ (PiTensorProduct.map _ (PiTensorProduct.tprod k f))
    simp only [PiTensorProduct.map_tprod]
    congr 1
    funext i
    change (f i).val (1 * D.diagonalBlock
      (Subgroup.inclusion (D.refine_parabolic_le E) p) i) =
        σ i ((E i).projection (D.refinementQuotient E p i)) ((f i).val 1)
    have he := (f i).property (D.refinementQuotient E p i) 1
    change (f i).val (D.diagonalBlock
      (Subgroup.inclusion (D.refine_parabolic_le E) p) i * 1) =
        σ i ((E i).projection (D.refinementQuotient E p i)) ((f i).val 1) at he
    simpa only [one_mul, mul_one] using he
  | add v w hv hw => simp only [map_add, hv, hw]

/-- The concrete forward map for associativity of parabolic induction. -/
def inductionRefinementEvaluation :
    (D.induction (externalTensorFamily (fun i => (E i).induction (σ i)))).IntertwiningMap
      ((D.refine E).induction
        ((externalTensorFamily σ).comp (D.refinementLeviEquiv E).toMonoidHom)) :=
  inductionCovarianceMap
    (V := ⨂[k] i, InducedSpace (E i).parabolic ((σ i).comp (E i).projection))
    (W := ⨂[k] i, W i)
    D.parabolic (D.refine E).parabolic (D.refine_parabolic_le E)
    ((externalTensorFamily (fun i => (E i).induction (σ i))).comp D.projection)
    (((externalTensorFamily σ).comp (D.refinementLeviEquiv E).toMonoidHom).comp
      (D.refine E).projection)
    (refinementEvaluation D E σ) (refinementEvaluation_covariance D E σ)

theorem inductionRefinementEvaluation_apply
    (f : InducedSpace D.parabolic
      ((externalTensorFamily (fun i => (E i).induction (σ i))).comp D.projection))
    (g : GeneralLinear n F) :
    (inductionRefinementEvaluation D E σ f).val g =
      refinementEvaluation D E σ (f.val g) := rfl

end FiniteGeneralLinear.BlockDecomposition
