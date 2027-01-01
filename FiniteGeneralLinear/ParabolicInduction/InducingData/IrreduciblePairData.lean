module

public import FiniteGeneralLinear.Core.TwoFamilyOrder
public import FiniteGeneralLinear.ParabolicInduction.Products.TwoFactorFamily
public import FiniteGeneralLinear.ParabolicInduction.InducingData.IrreducibleDataRefinement

/-! # Flattening a pair of products without a cuspidality assumption

The ordered inducing word of the flattened product is the concatenation
of the two original words. Induction in stages identifies the actual
binary induction with this flattened product.

## References

- Carmon2023, §5.1, branching tables (5.1)–(5.2), and Lemmas 5.2–5.4
(cuspidal Speh and Steinberg
  induction).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.IrreducibleInducingData

variable {F K : Type*} [Field F] [Field K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b)

/-- The consecutive two-block decomposition used to concatenate irreducible inducing data. -/
abbrev pairBlocks : BlockDecomposition (a + b) where
  length := 2
  size := (CuspidalBranching.composition ha hb).blocksFun
  coordinates := (CuspidalBranching.composition ha hb).blocksFinEquiv

/-- Regard two irreducible inducing data sets as a family over their two coarse blocks. -/
def pairFactors (D : IrreducibleInducingData F K a) (E : IrreducibleInducingData F K b) :
    ∀ i : Fin 2,
      IrreducibleInducingData F K ((CuspidalBranching.composition ha hb).blocksFun i) :=
  (piFinTwoEquiv _).symm ⟨D, E⟩

/-- Concatenate two ordered irreducible inducing data sets by block refinement. -/
def pair (D : IrreducibleInducingData F K a) (E : IrreducibleInducingData F K b) :
    IrreducibleInducingData F K (a + b) :=
  refine (pairBlocks ha hb) (pairFactors ha hb D E)

theorem pairFamily_word
    (P : ∀ i : Fin 2,
      IrreducibleInducingData F K ((CuspidalBranching.composition ha hb).blocksFun i)) :
    (refine (pairBlocks ha hb) P).word = (P 0).word ++ (P 1).word :=
  ofFn_twoFamilyEnumeration (fun i => (P i).blocks.length)
    (fun x => (⟨(P x.1).blocks.size x.2, (P x.1).characters x.2⟩ :
      GeneralLinearIrreducible F K))

theorem pair_word (D : IrreducibleInducingData F K a) (E : IrreducibleInducingData F K b) :
    (pair ha hb D E).word = D.word ++ E.word :=
  pairFamily_word ha hb (pairFactors ha hb D E)

variable [Finite F] [CharZero K] [IsAlgClosed K]

/-- Identify successive two-factor induction with the flattened induction of the paired data. -/
def pairFamilyInductionEquiv
    (P : ∀ i : Fin 2,
      IrreducibleInducingData F K ((CuspidalBranching.composition ha hb).blocksFun i)) :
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
      IrreducibleInducingData F K ((CuspidalBranching.composition ha hb).blocksFun i)) :
    (twoFactorInduction ha hb (P 0).inducedRep.ρ (P 1).inducedRep.ρ).character =
      (refine (pairBlocks ha hb) P).inducedRep.ρ.character :=
  Representation.char_iso (pairFamilyInductionEquiv ha hb P)

end FiniteGeneralLinear.IrreducibleInducingData
