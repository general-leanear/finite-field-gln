module

public import FiniteGeneralLinear.ParabolicInduction.Products.NormalizedInduction
public import FiniteGeneralLinear.ParabolicInduction.CuspidalData.CuspidalCorollaries
public import FiniteGeneralLinear.ParabolicInduction.CuspidalData.CuspidalConstituents

/-!
# Cuspidal inducing data

An ordered coordinate decomposition, positive-degree irreducible cuspidal
factors, and the resulting induced representation. Normalization relates this
to the standard parabolic products used in the matching theorem.

## References

- Carmon2023, §5.1, branching tables (5.1)–(5.2), and Lemmas 5.2–5.4
(cuspidal Speh and Steinberg
  induction).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

/-- Finite positive-degree cuspidal inducing data, allowing any block coordinates. -/
structure CuspidalData (F k : Type*) [Field F] [Field k] (n : ℕ) where
  /-- The positive block decomposition on which the cuspidal factors are specified. -/
  blocks : BlockDecomposition n
  positive : ∀ i, 0 < blocks.size i
  /-- The irreducible cuspidal character chosen for each block. -/
  characters : ∀ i, IrreducibleCharacter k (GeneralLinear (blocks.size i) F)
  cuspidal : ∀ i, IsCuspidal (characters i).representation

namespace CuspidalData

variable {F k : Type*} [Field F] [Field k] {n : ℕ} (D : CuspidalData F k n)

/-- The chosen irreducible factors. -/
abbrev factors (i : Fin D.blocks.length) := (D.characters i).representation

/-- The induced-function carrier for these cuspidal factors. -/
abbrev Space := InducedSpace D.blocks.parabolic
  ((externalTensorFamily D.factors).comp D.blocks.projection)

/-- The induced representation of the cuspidal data. -/
abbrev induced : Representation k (GeneralLinear n F) D.Space :=
  D.blocks.induction (externalTensorFamily D.factors)

/-- The positive composition used to put the data into standard form. -/
abbrev composition := D.blocks.normalization.composition

/-- Its block factors, transported along their degree equalities. -/
abbrev normalizedFactors := D.blocks.normalization.factors D.factors

instance (i) : Representation.IsIrreducible (D.normalizedFactors i) :=
  (irreducible_comp_groupEquiv_iff
    (generalLinearCongr (D.blocks.normalization.size_eq i))
    (D.factors (D.blocks.normalization.label i))).mp inferInstance

/-- The normalized factors remain cuspidal. -/
theorem normalized_cuspidal (i) : IsCuspidal (D.normalizedFactors i) :=
  IsCuspidal.degree_transport _ _ (D.cuspidal _)

variable [Finite F] [CharZero k] [IsAlgClosed k]

/-- The coordinate model agrees with its standard parabolic product. -/
def normalizedEquiv : D.induced.Equiv (parabolicProduct D.composition D.normalizedFactors) :=
  D.blocks.normalization.productInductionEquiv D.factors

/-- The multiset of cuspidal isomorphism classes of the inducing data. -/
def classes : Multiset (GeneralLinearIrreducible F k) := inducingClasses D.normalizedFactors

variable {V : Type*} [AddCommGroup V] [Module k V]

/-- A representation occurs in the product of these cuspidal factors. -/
def Supports (ρ : Representation k (GeneralLinear n F) V) : Prop :=
  IsSubrepresentation (V := V) (W := D.Space) ρ D.induced

/-- Occurrence is preserved when the parabolic is put in standard coordinates. -/
theorem Supports.normalized {D : CuspidalData F k n} {ρ : Representation k (GeneralLinear n F) V}
    (h : D.Supports ρ) :
    IsSubrepresentation (V := V)
      (W := ParabolicInductionSpace D.composition (externalTensorFamily D.normalizedFactors))
      ρ (parabolicProduct D.composition D.normalizedFactors) :=
  h.trans (IsSubrepresentation.of_equiv D.normalizedEquiv)

/-- Uniqueness in Proposition 3.22: common nonzero constituents force the same cuspidal multiset. -/
theorem classes_eq_of_common [Nontrivial V] (E : CuspidalData F k n)
    (ρ : Representation k (GeneralLinear n F) V) (hD : D.Supports ρ) (hE : E.Supports ρ) :
    D.classes = E.classes := by
  by_contra hne
  obtain ⟨A, hA⟩ := exists_nonzero_intertwiner_of_common_subrepresentation
    (U := V)
    (V := ParabolicInductionSpace D.composition (externalTensorFamily D.normalizedFactors))
    (W := ParabolicInductionSpace E.composition (externalTensorFamily E.normalizedFactors)) ρ
    (parabolicProduct D.composition D.normalizedFactors)
    (parabolicProduct E.composition E.normalizedFactors) hD.normalized hE.normalized
  exact hA (cuspidal_intertwiner_eq_zero_of_multiset_ne D.normalizedFactors E.normalizedFactors
    D.normalized_cuspidal E.normalized_cuspidal hne A)

end CuspidalData

end FiniteGeneralLinear
