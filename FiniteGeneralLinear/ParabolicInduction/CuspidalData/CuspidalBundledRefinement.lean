module

public import FiniteGeneralLinear.ParabolicInduction.CuspidalData.CuspidalBundledInduction
public import FiniteGeneralLinear.ParabolicInduction.CuspidalData.CuspidalDataRefinement

/-! # Induction in stages for bundled cuspidal products -/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.CuspidalData

variable {F K : Type*} [Field F] [Finite F] [Field K] [CharZero K] [IsAlgClosed K]
  {n : ℕ}

/-- Keep the actual induced-function carriers bundled during the refinement. -/
def bundledRefinementEquiv (B : BlockDecomposition n)
    (D : ∀ i, CuspidalData F K (B.size i)) :
    Representation.Equiv
      (B.induction (externalTensorFamily (fun i => (D i).inducedRep.ρ)))
      (refine B D).inducedRep.ρ :=
  refinementEquiv B D

end FiniteGeneralLinear.CuspidalData
