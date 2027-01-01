module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.BlockRefinement
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.InductionTensorFamily
public import FiniteGeneralLinear.FiniteGroup.TensorFamilies.TensorFamilyInductionCoordinates
public import FiniteGeneralLinear.FiniteGroup.Representations.RepresentationEquivalences
public import FiniteGeneralLinear.FiniteGroup.Induction.InductionBaseChange
public import FiniteGeneralLinear.FiniteGroup.Induction.InductionRelabeling

/-!
# Associativity of parabolic induction

Inducing within each coarse block and then inducing to the ambient group is
induction from the flattened refinement. This is Proposition 3.3 for an
arbitrary finite family of blocks, including empty blocks.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.BlockDecomposition

variable {n : ℕ} {F k : Type*} [Field F] [Finite F]
  [Field k]
  (D : BlockDecomposition n) (E : ∀ i, BlockDecomposition (D.size i))
  {W : Fin D.length → Type*}
  [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]

/-- Proposition 3.3: induction in stages for a refinement of ordered blocks. -/
def inductionRefinementEquiv (σ : ∀ i, Representation k ((E i).Levi (F := F)) (W i)) :
    Representation.Equiv
      (D.induction (externalTensorFamily (fun i => (E i).induction (σ i))))
      ((D.refine E).induction
        ((externalTensorFamily σ).comp (D.refinementLeviEquiv E).toMonoidHom)) := by
  let H := D.refinementSubgroup (F := F) E
  let eH := D.refinementSubgroupEquiv (F := F) E
  let τ := externalTensorFamily (fun i => (σ i).comp (E i).projection)
  let τH := τ.comp eH.symm.toMonoidHom
  let X := H.comap (D.projection (F := F))
  let τX := τH.comp (subgroupPullbackMap D.projection H)
  let eR := D.refinementParabolicEquiv (F := F) E
  have hτ : τX.comp eR.toMonoidHom =
      ((externalTensorFamily σ).comp (D.refinementLeviEquiv E).toMonoidHom).comp
        (D.refine E).projection := by
    apply MonoidHom.ext
    intro g
    change (externalTensorFamily σ)
      (MonoidHom.piMap (fun i => (E i).projection) (D.refinementQuotient E g)) =
        (externalTensorFamily σ) (D.refinementLeviEquiv E ((D.refine E).projection g))
    rw [D.refinement_projection]
  let a := coindTensorFamilyEquivModular (fun i => (E i).parabolic)
    (fun i => (σ i).comp (E i).projection)
  let b : (Representation.coind (MonoidHom.piMap (fun i => (E i).parabolic.subtype)) τ).Equiv
      (induced H τH) := coindDomainTransport eH H.subtype τ
  let c := representationCompEquiv
    (V := PiTensorProduct k
      (fun i => InducedSpace (E i).parabolic ((σ i).comp (E i).projection)))
    (W := InducedSpace H τH) D.projection (a.trans b)
  let d := inductionBaseChange D.projection D.projection_surjective H τH
  refine (coindEquiv D.parabolic.subtype (c.trans d)).trans ?_
  refine (coindTransitivity X.subtype D.parabolic.subtype τX).trans ?_
  have u := coindDomainEquiv eR (D.parabolic.subtype.comp X.subtype) τX
  change Representation.Equiv
    (Representation.coind (D.parabolic.subtype.comp X.subtype) τX)
    (Representation.coind (D.refine E).parabolic.subtype
      (((externalTensorFamily σ).comp (D.refinementLeviEquiv E).toMonoidHom).comp
        (D.refine E).projection))
  let v : Representation.Equiv (τX.comp eR.toMonoidHom)
      (((externalTensorFamily σ).comp (D.refinementLeviEquiv E).toMonoidHom).comp
        (D.refine E).projection) := by
    rw [hτ]
    exact Representation.Equiv.refl _
  exact u.trans (coindEquiv (D.refine E).parabolic.subtype v)

end FiniteGeneralLinear.BlockDecomposition
