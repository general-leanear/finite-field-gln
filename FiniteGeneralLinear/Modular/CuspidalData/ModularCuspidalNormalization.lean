module

public import FiniteGeneralLinear.Modular.CuspidalData.ModularCuspidalData
public import FiniteGeneralLinear.ParabolicInduction.Products.NormalizedInduction
public import FiniteGeneralLinear.ParabolicInduction.CuspidalData.CuspidalDegreeTransport
public import FiniteGeneralLinear.FiniteGroup.TensorFamilies.TensorFamilyRegroup

/-!
# Normalizing cuspidal data in arbitrary characteristic

All blocks of modular cuspidal data have positive degree. The normalization
labels are therefore a bijection, and reindexing the actual tensor product
identifies it with the normalized inducing tensor. Combined with the
existing parabolic coordinate change, this gives a representation
equivalence with the standard parabolic product without using characters
or semisimplicity.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.BlockDecomposition.Normalization

variable {F k : Type*} [Field F] [Field k] {n : ℕ} {D : BlockDecomposition n}
  (N : D.Normalization) {V : Fin D.length → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- For a positive block decomposition, normalizing its tensor product is
an actual representation equivalence in arbitrary coefficient characteristic. -/
def tensorEquivOfPositive (hpos : ∀ j, 0 < D.size j)
    (π : ∀ j, Representation k (GeneralLinear (D.size j) F) (V j)) :
    Representation.Equiv ((externalTensorFamily π).comp N.leviEquiv.toMonoidHom)
      (externalTensorFamily (N.factors π)) := by
  let e : Fin N.composition.length ≃ Fin D.length :=
    Equiv.ofBijective N.label ⟨N.label.injective, fun j => N.covers j (hpos j)⟩
  refine Representation.Equiv.mk (PiTensorProduct.reindex k V e.symm) ?_
  intro g
  have h := (PiTensorProduct.map_comp_reindex_eq
    (fun j => π j (N.leviEquiv g j)) e.symm).symm
  have hf : (fun i => π (e i) (N.leviEquiv g (e i))) =
      fun i => N.factors π i (g i) := by
    funext i
    change π (N.label i) (N.leviEquiv g (N.label i)) = _
    rw [N.leviEquiv_apply]
    rfl
  change (PiTensorProduct.reindex k V e.symm).toLinearMap.comp
      (PiTensorProduct.map (fun j => π j (N.leviEquiv g j))) =
    (PiTensorProduct.map (fun i => N.factors π i (g i))).comp
      (PiTensorProduct.reindex k V e.symm).toLinearMap
  simp only [Equiv.symm_symm] at h
  rw [hf] at h
  exact h

end FiniteGeneralLinear.BlockDecomposition.Normalization

namespace FiniteGeneralLinear.ModularCuspidalData

variable {F k : Type*} [Field F] [Field k] {n : ℕ} (D : ModularCuspidalData F k n)

/-- The standard positive composition of the ordered cuspidal data. -/
abbrev composition := D.blocks.normalization.composition

/-- The original cuspidal factors transported to the standard composition. -/
abbrev normalizedFactors := D.blocks.normalization.factors D.factor

/-- Degree transport preserves cuspidality of every normalized factor. -/
theorem normalized_cuspidal (i) : IsCuspidal (D.normalizedFactors i) :=
  IsCuspidal.degree_transport _ _ (D.cuspidal _)

/-- The original inducing tensor is the normalized tensor after pulling
back by the normalized Levi isomorphism. -/
def normalizedTensorEquiv :
    Representation.Equiv
      ((externalTensorFamily D.factor).comp D.blocks.normalization.leviEquiv.toMonoidHom)
      (externalTensorFamily D.normalizedFactors) :=
  D.blocks.normalization.tensorEquivOfPositive D.positive D.factor

/-- The actual cuspidal induction agrees with its standard parabolic
product, in arbitrary coefficient characteristic. -/
def normalizedEquiv : D.induced.Equiv (parabolicProduct D.composition D.normalizedFactors) :=
  (D.blocks.normalization.inductionEquiv (externalTensorFamily D.factor)).trans
    (coindEquiv (parabolic D.composition).subtype
      (representationCompEquiv (leviProjection D.composition) D.normalizedTensorEquiv))

end FiniteGeneralLinear.ModularCuspidalData
