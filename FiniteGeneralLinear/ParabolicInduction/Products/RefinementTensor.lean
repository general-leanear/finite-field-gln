module

public import FiniteGeneralLinear.FiniteGroup.TensorFamilies.TensorFamilyRegroup
public import FiniteGeneralLinear.ParabolicInduction.Blocks.BlockRefinement

/-!
# Tensor factors under a block refinement

Regrouping the Levi factors of a refined block decomposition is an actual
representation equivalence. The construction is valid in arbitrary
coefficient characteristic, and uses the canonical tensor regrouping on
pure tensors rather than comparison of ordinary characters.
-/

@[expose] public section

noncomputable section
namespace FiniteGeneralLinear.BlockDecomposition
open Module
open scoped TensorProduct

variable {n : ℕ} {F k : Type*} [Field F] [Field k]
  (D : BlockDecomposition n) (E : ∀ i, BlockDecomposition (D.size i))
  {W : ∀ i, Fin (E i).length → Type*}
  [∀ i j, AddCommGroup (W i j)] [∀ i j, Module k (W i j)]
  [∀ i j, Module.Finite k (W i j)]

/-- Nested Levi tensor factors agree with the factors for the flattened
block decomposition, including in modular characteristic. -/
def refinementTensorEquivModular
    (ρ : ∀ i j, Representation k (GeneralLinear ((E i).size j) F) (W i j)) :
    Representation.Equiv ((externalTensorFamily (fun i => externalTensorFamily (ρ i))).comp
      (D.refinementLeviEquiv E).toMonoidHom)
      (externalTensorFamily (fun a =>
        ρ (D.refinementOrder E a).1 (D.refinementOrder E a).2)) := by
  let b := fun p : D.RefinedLabels E => Module.finBasis k (W p.1 p.2)
  let τ := fun p : D.RefinedLabels E => ρ p.1 p.2
  let r := externalTensorIndexedSigmaEquiv b τ (D.refinementOrder E).toEquiv
  have he : piIndexedSigmaGroup (G := fun p : D.RefinedLabels E =>
      GeneralLinear ((E p.1).size p.2) F) (D.refinementOrder E).toEquiv =
      D.refinementLeviEquiv E := by
    have hs : (piIndexedSigmaGroup (G := fun p : D.RefinedLabels E =>
        GeneralLinear ((E p.1).size p.2) F) (D.refinementOrder E).toEquiv).symm =
        (D.refinementLeviEquiv E).symm := by
      apply MulEquiv.ext
      intro d
      funext a
      rfl
    simpa only [MulEquiv.symm_symm] using congrArg (fun x => x.symm) hs
  change Representation.Equiv
      (externalTensorFamily (fun a =>
        ρ (D.refinementOrder E a).1 (D.refinementOrder E a).2))
      ((externalTensorFamily (fun i => externalTensorFamily (ρ i))).comp
        (piIndexedSigmaGroup (G := fun p : D.RefinedLabels E =>
          GeneralLinear ((E p.1).size p.2) F) (D.refinementOrder E).toEquiv).toMonoidHom) at r
  rw [he] at r
  exact r.symm

end FiniteGeneralLinear.BlockDecomposition
