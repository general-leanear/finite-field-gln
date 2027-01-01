module

public import FiniteGeneralLinear.FiniteGroup.Representations.IrreducibleRepresentationClasses
public import FiniteGeneralLinear.FiniteGroup.Constituents.Subquotients
public import FiniteGeneralLinear.ParabolicInduction.CuspidalData.CuspidalCorollaries
public import FiniteGeneralLinear.ParabolicInduction.Products.SingleBlockInduction
public import FiniteGeneralLinear.ParabolicInduction.CuspidalData.CuspidalConstituents

/-!
# Cuspidal inducing data in arbitrary characteristic

The existing characteristic-zero support uses ordinary irreducible
characters and subrepresentations. In modular characteristic, ordinary
characters need not identify irreducibles and an irreducible constituent
need not be a subrepresentation. This version records genuine isomorphism
classes and occurrence as a subquotient. Subquotient inducing data need not
be unique in modular characteristic; they do not by themselves define a
canonical cuspidal support.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

universe u v

/-- Cuspidal isomorphism classes on a positive ordered block decomposition. -/
structure ModularCuspidalData (F : Type v) (k : Type u) [Field F] [Field k] (n : ℕ) where
  /-- The coordinate blocks of the inducing parabolic. -/
  blocks : BlockDecomposition n
  /-- Every block has positive size. -/
  positive : ∀ i, 0 < blocks.size i
  /-- The irreducible isomorphism class on each block. -/
  factors : ∀ i, IrreducibleRepresentationClass k (GeneralLinear (blocks.size i) F)
  /-- Each selected irreducible factor is cuspidal. -/
  cuspidal : ∀ i, IsCuspidal (factors i).representation

namespace ModularCuspidalData

variable {F : Type v} {k : Type u} [Field F] [Field k] {n : ℕ}
  (D : ModularCuspidalData F k n)

/-- Chosen actual representations of the factors. -/
abbrev factor (i : Fin D.blocks.length) := (D.factors i).representation

/-- The induced-function space carrying these data. -/
abbrev Space := InducedSpace D.blocks.parabolic
  ((externalTensorFamily D.factor).comp D.blocks.projection)

/-- The induced representation in the chosen coordinate model. -/
abbrev induced : Representation k (GeneralLinear n F) D.Space :=
  D.blocks.induction (externalTensorFamily D.factor)

/-- The multiset of degree-labeled irreducible isomorphism classes. -/
def classes : Multiset (Σ n, IrreducibleRepresentationClass k (GeneralLinear n F)) :=
  familyMultiset (fun i => ⟨D.blocks.size i, D.factors i⟩)

/-- A representation is supported by these data if it is a subquotient of
their parabolic induction. -/
def Supports {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Representation k (GeneralLinear n F) V) : Prop :=
  IsSubquotient ρ D.induced

/-- Embedding in the cuspidal induction, a stronger condition than
subquotient occurrence in modular characteristic. -/
def Embeds {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Representation k (GeneralLinear n F) V) : Prop :=
  IsSubrepresentation ρ D.induced

/-- An embedding in the inducing representation gives a subquotient
occurrence. -/
theorem Embeds.supports {V : Type*} [AddCommGroup V] [Module k V]
    {ρ : Representation k (GeneralLinear n F) V} (h : D.Embeds ρ) : D.Supports ρ :=
  h.isSubquotient

/-- A single positive block carrying a cuspidal irreducible class. -/
def single (hn : 0 < n) (c : IrreducibleRepresentationClass k (GeneralLinear n F))
    (hc : IsCuspidal c.representation) : ModularCuspidalData F k n where
  blocks := BlockDecomposition.single n
  positive _ := hn
  factors _ := c
  cuspidal _ := hc

/-- The induction of one cuspidal factor is that factor itself. -/
def singleInducedEquiv (hn : 0 < n) (c : IrreducibleRepresentationClass k (GeneralLinear n F))
    (hc : IsCuspidal c.representation) : (single hn c hc).induced.Equiv c.representation :=
  BlockDecomposition.singleFactorInductionEquiv c.representation

/-- The support label of one cuspidal block is its singleton isomorphism
class. -/
theorem single_classes (hn : 0 < n) (c : IrreducibleRepresentationClass k (GeneralLinear n F))
    (hc : IsCuspidal c.representation) :
    (single hn c hc).classes = {⟨n, c⟩} := by
  change familyMultiset (fun _ : Fin 1 =>
    (⟨n, c⟩ : Σ n, IrreducibleRepresentationClass k (GeneralLinear n F))) = _
  simp [familyMultiset, Finset.univ_unique]

/-- A positive-degree cuspidal irreducible embeds in its own one-factor
cuspidal induction, in arbitrary coefficient characteristic. -/
theorem exists_embedding_of_isCuspidal {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (hn : 0 < n) (ρ : Representation k (GeneralLinear n F) V) [Representation.IsIrreducible ρ]
    (hρ : IsCuspidal ρ) : ∃ D : ModularCuspidalData F k n, D.Embeds ρ ∧
      D.classes = {⟨n, IrreducibleRepresentationClass.ofRepresentation ρ⟩} := by
  let c := IrreducibleRepresentationClass.ofRepresentation ρ
  obtain ⟨e⟩ := (IrreducibleRepresentationClass.ofRepresentation_eq_iff ρ c.representation).mp
    (IrreducibleRepresentationClass.ofRepresentation_representation c).symm
  let D := single hn c (hρ.of_equiv e)
  refine ⟨D, ?_, ?_⟩
  · exact IsSubrepresentation.of_equiv
      (e.trans (singleInducedEquiv hn c (hρ.of_equiv e)).symm)
  · exact single_classes hn c (hρ.of_equiv e)

/-- A positive-degree cuspidal irreducible occurs as a subquotient of its
one-factor cuspidal induction. -/
theorem exists_support_of_isCuspidal {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (hn : 0 < n) (ρ : Representation k (GeneralLinear n F) V) [Representation.IsIrreducible ρ]
    (hρ : IsCuspidal ρ) : ∃ D : ModularCuspidalData F k n, D.Supports ρ ∧
      D.classes = {⟨n, IrreducibleRepresentationClass.ofRepresentation ρ⟩} := by
  obtain ⟨D, hD, hc⟩ := exists_embedding_of_isCuspidal hn ρ hρ
  exact ⟨D, hD.supports D, hc⟩

end ModularCuspidalData

end FiniteGeneralLinear
