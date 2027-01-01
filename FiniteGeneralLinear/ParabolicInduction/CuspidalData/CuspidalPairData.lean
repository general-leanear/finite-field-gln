module

public import FiniteGeneralLinear.ParabolicInduction.Products.TwoFactorInduction
public import FiniteGeneralLinear.ParabolicInduction.Products.TwoFactorFamily
public import FiniteGeneralLinear.ParabolicInduction.CuspidalData.CuspidalDataRefinement
public import FiniteGeneralLinear.ParabolicInduction.CuspidalData.CuspidalBundledInduction
public import FiniteGeneralLinear.ParabolicInduction.Support.CuspidalSupportProduct
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TwoTensorFamily

/-! # Flattening a pair of cuspidal products

Apply the source's induction-in-stages equivalence to two actual cuspidal
inducing data. Their flattened inducing multiset is the sum of the two
multisets. No coordinate or equivalence of the resulting inductions is
assumed.

## References

- Carmon2023, §5.1, branching tables (5.1)–(5.2), and Lemmas 5.2–5.4
(cuspidal Speh and Steinberg
  induction).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.CuspidalData

open CuspidalBranching

variable {F K : Type*} [Field F] [Field K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b)

/-- Regard two cuspidal inducing data sets as a dependent family over the two coarse blocks. -/
def pairFactors (D : CuspidalData F K a) (E : CuspidalData F K b) :
    ∀ i : Fin 2, CuspidalData F K ((CuspidalBranching.composition ha hb).blocksFun i) :=
  (piFinTwoEquiv _).symm ⟨D, E⟩

/-- The consecutive two-block decomposition with positive dimensions `a` and `b`. -/
abbrev pairBlocks : BlockDecomposition (a + b) where
  length := 2
  size := (CuspidalBranching.composition ha hb).blocksFun
  coordinates := (CuspidalBranching.composition ha hb).blocksFinEquiv

/-- Concatenate two cuspidal inducing data sets by refining their consecutive two-block
decomposition. -/
def pair (D : CuspidalData F K a) (E : CuspidalData F K b) : CuspidalData F K (a + b) :=
  refine (pairBlocks ha hb) (pairFactors ha hb D E)

variable [Finite F] [CharZero K] [IsAlgClosed K]

theorem pair_classes (D : CuspidalData F K a) (E : CuspidalData F K b) :
    (pair ha hb D E).classes = D.classes + E.classes := by
  rw [pair, classes_refine]
  change (∑ i : Fin 2, (pairFactors ha hb D E i).classes) = _
  rw [Fin.sum_univ_two]
  rfl

/-- Induction in stages for an abstract family of two cuspidal products. -/
def pairFamilyInductionEquiv
    (P : ∀ i : Fin 2,
      CuspidalData F K ((CuspidalBranching.composition ha hb).blocksFun i)) :
    Representation.Equiv
      (twoFactorInduction ha hb (P 0).inducedRep.ρ (P 1).inducedRep.ρ)
      (refine (pairBlocks ha hb) P).inducedRep.ρ := by
  let V : Fin 2 → Type _ := fun i => (P i).inducedRep
  let π : ∀ i : Fin 2, Representation K
      (GeneralLinear ((CuspidalBranching.composition ha hb).blocksFun i) F) (V i) :=
    fun i => (P i).inducedRep.ρ
  let u := twoFactorInductionFamilyEquiv (F := F) (K := K) ha hb (V := V) π
  let v := refinementEquiv (pairBlocks ha hb) P
  exact u.trans v

omit [CharZero K] [IsAlgClosed K] in
theorem pairFamilyInduction_character
    (P : ∀ i : Fin 2,
      CuspidalData F K ((CuspidalBranching.composition ha hb).blocksFun i)) :
    (twoFactorInduction ha hb (P 0).inducedRep.ρ (P 1).inducedRep.ρ).character =
      (refine (pairBlocks ha hb) P).inducedRep.ρ.character :=
  Representation.char_iso (pairFamilyInductionEquiv ha hb P)

/-- Induction in stages, in the binary tensor convention. -/
def pairInductionEquiv (D : CuspidalData F K a) (E : CuspidalData F K b) :=
  pairFamilyInductionEquiv ha hb (pairFactors ha hb D E)

theorem single_classes {n : ℕ} (hn : 0 < n)
    (χ : IrreducibleCharacter K (GeneralLinear n F)) (hc : IsCuspidal χ.representation) :
    (single hn χ hc).classes = ({⟨n, χ⟩} : Multiset (GeneralLinearIrreducible F K)) := by
  rw [classes_eq_raw, familyMultiset_eq_sum]
  change (∑ _ : Fin 1, ({⟨n, χ⟩} : Multiset (GeneralLinearIrreducible F K))) = _
  simp

end FiniteGeneralLinear.CuspidalData
