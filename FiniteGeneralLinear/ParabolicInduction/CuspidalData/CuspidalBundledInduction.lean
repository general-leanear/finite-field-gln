module

public import FiniteGeneralLinear.ParabolicInduction.CuspidalData.CuspidalData

/-! # The actual cuspidal product as a bundled representation

Bundling its function space and module structure avoids repeatedly
elaborating the nested tensor and coinduction spaces in induction in stages.

## References

- Carmon2023, §5.1, branching tables (5.1)–(5.2), and Lemmas 5.2–5.4
(cuspidal Speh and Steinberg
  induction).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.CuspidalData

variable {F K : Type*} [Field F] [Field K] {n : ℕ}

/-- The source's cuspidal product, with its actual induced-function carrier. -/
def inducedRep (D : CuspidalData F K n) : Rep K (GeneralLinear n F) :=
  Rep.of (X := D.Space) D.induced

/-- Bundling cuspidal induction as an FDRep leaves its character unchanged. -/
theorem inducedRep_character (D : CuspidalData F K n) :
    D.inducedRep.ρ.character = Representation.character (V := D.Space) D.induced := rfl

instance inducedRep_finite [Finite F] (D : CuspidalData F K n) :
    Module.Finite K D.inducedRep := by
  let := Fintype.ofFinite (GeneralLinear n F)
  change Module.Finite K D.Space
  exact Module.Finite.of_injective (Submodule.subtype _) Subtype.val_injective

end FiniteGeneralLinear.CuspidalData
