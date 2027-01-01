module

public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorIntertwiners
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Restriction of an external tensor product to its first factor

After restricting from `G × H` to `G`, evaluation against a linear functional
on the second factor is an intertwiner to the first factor. Over a field it
is surjective whenever the functional is nonzero.
Contractions also separate tensors, so a nonzero tensor fixed by a subgroup
acting only on the first factor gives a nonzero subgroup-fixed first vector.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped TensorProduct

variable {k G H V W : Type*} [Field k] [Group G] [Group H]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Contract the second tensor factor after restricting to the first group. -/
def externalTensorFirstEvaluation (ρ : Representation k G V) (τ : Representation k H W)
    (ℓ : W →ₗ[k] k) :
    Representation.IntertwiningMap ((externalTensor ρ τ).comp (MonoidHom.inl G H)) ρ where
  toLinearMap := (TensorProduct.rid k V).toLinearMap.comp (TensorProduct.map LinearMap.id ℓ)
  isIntertwining' g := by
    apply TensorProduct.ext
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro w
    change (TensorProduct.rid k V) (TensorProduct.map LinearMap.id ℓ
      (externalTensor ρ τ (g, 1) (v ⊗ₜ[k] w))) =
      ρ g ((TensorProduct.rid k V) (TensorProduct.map LinearMap.id ℓ (v ⊗ₜ[k] w)))
    simp [externalTensor, Representation.tprod]

/-- A nonzero functional gives a surjective contraction to the first factor. -/
theorem externalTensorFirstEvaluation_surjective (ρ : Representation k G V)
    (τ : Representation k H W) (ℓ : W →ₗ[k] k) (hℓ : ℓ ≠ 0) :
    Function.Surjective (externalTensorFirstEvaluation ρ τ ℓ) := by
  have hex : ∃ w : W, ℓ w ≠ 0 := by
    by_contra h
    push Not at h
    apply hℓ
    ext w
    exact h w
  obtain ⟨w, hw⟩ := hex
  intro v
  refine ⟨v ⊗ₜ[k] ((ℓ w)⁻¹ • w), ?_⟩
  change (TensorProduct.rid k V) (TensorProduct.map LinearMap.id ℓ
    (v ⊗ₜ[k] ((ℓ w)⁻¹ • w))) = v
  simp [hw]

/-- Contraction against a suitable second-factor functional detects every
nonzero tensor, without finite-dimensionality assumptions. -/
theorem exists_externalTensorFirstEvaluation_ne_zero (ρ : Representation k G V)
    (τ : Representation k H W) (v : V ⊗[k] W) (hv : v ≠ 0) :
    ∃ ℓ : W →ₗ[k] k, externalTensorFirstEvaluation ρ τ ℓ v ≠ 0 := by
  classical
  by_contra! hzero
  let b := Module.Free.chooseBasis k W
  let e := TensorProduct.equivFinsuppOfBasisRight (M := V) b
  apply hv
  apply e.injective
  ext i
  rw [map_zero, Finsupp.zero_apply]
  change TensorProduct.equivFinsuppOfBasisRight b v i = 0
  rw [TensorProduct.equivFinsuppOfBasisRight_apply]
  exact hzero (b.coord i)

/-- A nonzero tensor fixed by a subgroup acting on its first factor gives
a nonzero fixed vector in that first factor, in arbitrary characteristic. -/
theorem exists_firstFactor_subgroup_fixed_of_externalTensor
    (ρ : Representation k G V) (τ : Representation k H W) (N : Subgroup G)
    (v : V ⊗[k] W) (hv : v ≠ 0)
    (hfix : ∀ g : N, externalTensor ρ τ (g.val, 1) v = v) :
    ∃ x : V, x ≠ 0 ∧ x ∈ Representation.invariants (ρ.comp N.subtype) := by
  obtain ⟨ℓ, hℓ⟩ := exists_externalTensorFirstEvaluation_ne_zero ρ τ v hv
  let T := externalTensorFirstEvaluation ρ τ ℓ
  refine ⟨T v, hℓ, ?_⟩
  intro g
  change ρ g.val (T v) = T v
  rw [← T.isIntertwining]
  exact congrArg T (hfix g)

variable {U : Type*} [AddCommGroup U] [Module k U] [Nontrivial W]

/-- A quotient onto an external tensor product yields a quotient onto its
first factor after restriction to the first group. -/
theorem exists_firstFactor_quotient_of_externalTensor
    (ρ : Representation k (G × H) U) (τ : Representation k G V)
    (σ : Representation k H W) (A : ρ.IntertwiningMap (externalTensor τ σ))
    (hA : Function.Surjective A) :
    ∃ B : Representation.IntertwiningMap (ρ.comp (MonoidHom.inl G H)) τ,
      Function.Surjective B := by
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one k hw
  have hℓne : ℓ ≠ 0 := by
    intro h
    rw [h] at hℓ
    exact one_ne_zero hℓ.symm
  let B := externalTensorFirstEvaluation τ σ ℓ
  exact ⟨B.comp (intertwinerComp (MonoidHom.inl G H) A),
    (externalTensorFirstEvaluation_surjective τ σ ℓ hℓne).comp hA⟩

end FiniteGeneralLinear
