module

public import FiniteGeneralLinear.ParabolicInduction.Products.TwoFactorInduction
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TwoTensorFamily

/-! # The two-factor and tensor-family conventions for induction

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F K : Type*} [Field F] [Field K]
  {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {V : Fin 2 → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

/-- Identify binary parabolic induction with the family-indexed parabolic product for the same two
factors. -/
def twoFactorInductionFamilyEquiv
    (π : ∀ i : Fin 2, Representation K
      (GeneralLinear ((CuspidalBranching.composition ha hb).blocksFun i) F) (V i)) :
    (twoFactorInduction ha hb (π 0) (π 1)).Equiv
      (parabolicProduct (CuspidalBranching.composition ha hb) π) :=
  coindEquiv (parabolic (CuspidalBranching.composition ha hb)).subtype
    (representationCompEquiv (leviProjection (CuspidalBranching.composition ha hb))
      (externalTensorFamilyTwoEquiv π).symm)

/-- Binary induction and induction from its two-factor family have the same character. -/
theorem twoFactorInductionFamily_character
    (π : ∀ i : Fin 2, Representation K
      (GeneralLinear ((CuspidalBranching.composition ha hb).blocksFun i) F) (V i)) :
    (twoFactorInduction ha hb (π 0) (π 1)).character =
      (parabolicProduct (CuspidalBranching.composition ha hb) π).character :=
  Representation.char_iso (twoFactorInductionFamilyEquiv ha hb π)

end FiniteGeneralLinear
