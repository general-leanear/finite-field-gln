module

public import FiniteGeneralLinear.Modular.CuspidalData.ModularCuspidalData
public import FiniteGeneralLinear.ParabolicInduction.Products.RefinementTensor
public import FiniteGeneralLinear.ParabolicInduction.Products.ParabolicAssociativity
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.SubquotientTensorFamily
public import FiniteGeneralLinear.FiniteGroup.Constituents.SubquotientInduction

/-!
# Refining modular cuspidal data

Cuspidal factors in the blocks of a coarser parabolic can be collected into
one refined family. Their tensor products are identified without assuming
that the coefficient characteristic is zero.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.ModularCuspidalData

variable {F k : Type*} [Field F] [Field k] {n : ℕ}
  (B : BlockDecomposition n) (D : ∀ i, ModularCuspidalData F k (B.size i))

/-- Flatten the cuspidal labels in all coarse blocks. -/
abbrev refine : ModularCuspidalData F k n where
  blocks := B.refine (fun i => (D i).blocks)
  positive a := (D (B.refinementOrder (fun i => (D i).blocks) a).1).positive _
  factors a := (D (B.refinementOrder (fun i => (D i).blocks) a).1).factors _
  cuspidal a := (D (B.refinementOrder (fun i => (D i).blocks) a).1).cuspidal _

/-- Refinement adds the multisets of the original cuspidal labels. -/
theorem classes_refine : (refine B D).classes = ∑ i, (D i).classes := by
  rw [classes, familyMultiset_eq_sum]
  simp_rw [classes, familyMultiset_eq_sum]
  let f := fun a : B.RefinedLabels (fun i => (D i).blocks) =>
    ({⟨(D a.1).blocks.size a.2, (D a.1).factors a.2⟩} :
      Multiset (Σ n, IrreducibleRepresentationClass k (GeneralLinear n F)))
  change (∑ a, f (B.refinementOrder (fun i => (D i).blocks) a)) =
    ∑ i, ∑ j, f (toLex ⟨i, j⟩)
  exact (Equiv.sum_comp (B.refinementOrder (fun i => (D i).blocks)).toEquiv f).trans
    (Fintype.sum_sigma f)

/-- The nested cuspidal factors agree with the factors of the refined
decomposition as representations of the refined Levi group. -/
def refinementTensorEquiv :
    Representation.Equiv
      ((externalTensorFamily (fun i => externalTensorFamily (D i).factor)).comp
        (B.refinementLeviEquiv (fun i => (D i).blocks)).toMonoidHom)
      (externalTensorFamily (refine B D).factor) :=
  B.refinementTensorEquivModular (fun i => (D i).blocks) (fun i j => (D i).factor j)

variable [Finite F]

/-- Induction in stages identifies the nested cuspidal product with the
refined one in arbitrary coefficient characteristic. -/
def refinementEquiv :
    Representation.Equiv (B.induction (externalTensorFamily (fun i => (D i).induced)))
      (refine B D).induced :=
  (B.inductionRefinementEquiv (fun i => (D i).blocks)
    (fun i => externalTensorFamily (D i).factor)).trans
    (coindEquiv (refine B D).blocks.parabolic.subtype
      (representationCompEquiv (refine B D).blocks.projection (refinementTensorEquiv B D)))

variable {V : Fin B.length → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- Embeddings of the coarse factors in cuspidal inductions combine to an
embedding in the refined induction. -/
theorem embeds_induction (ρ : ∀ i, Representation k (GeneralLinear (B.size i) F) (V i))
    (h : ∀ i, (D i).Embeds (ρ i)) :
    (refine B D).Embeds
      (V := InducedSpace (k := k) (V := PiTensorProduct k V) B.parabolic
        ((externalTensorFamily ρ).comp B.projection))
      (B.induction (externalTensorFamily ρ)) := by
  let M := InducedSpace (k := k) (V := PiTensorProduct k (fun i => (D i).Space)) B.parabolic
    ((externalTensorFamily (fun i => (D i).induced)).comp B.projection)
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  let : Module k M := M.module
  exact IsSubrepresentation.trans
    (U := InducedSpace B.parabolic ((externalTensorFamily ρ).comp B.projection))
    (V := M) (W := (refine B D).Space)
    (((IsSubrepresentation.externalTensorFamily (V := V) (W := fun i => (D i).Space) h).comp
      B.projection).coind (V := PiTensorProduct k V)
        (W := PiTensorProduct k (fun i => (D i).Space)) B.parabolic.subtype)
    (IsSubrepresentation.of_equiv (V := M) (W := (refine B D).Space) (refinementEquiv B D))

/-- Replacing each coarse factor by a cuspidal induction that contains it
as a subquotient gives an occurrence in the refined induction. -/
theorem supports_induction (ρ : ∀ i, Representation k (GeneralLinear (B.size i) F) (V i))
    (h : ∀ i, (D i).Supports (ρ i)) :
    (refine B D).Supports
      (V := InducedSpace (k := k) (V := PiTensorProduct k V) B.parabolic
        ((externalTensorFamily ρ).comp B.projection))
      (B.induction (externalTensorFamily ρ)) := by
  let M := InducedSpace (k := k) (V := PiTensorProduct k (fun i => (D i).Space)) B.parabolic
    ((externalTensorFamily (fun i => (D i).induced)).comp B.projection)
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  let : Module k M := M.module
  have ht : IsSubquotient
      (U := InducedSpace B.parabolic ((externalTensorFamily ρ).comp B.projection))
      (V := M) (B.induction (externalTensorFamily ρ))
      (B.induction (externalTensorFamily (fun i => (D i).induced))) :=
    ((IsSubquotient.externalTensorFamily (V := V) (W := fun i => (D i).Space) h).comp
      B.projection).induced B.parabolic
  exact ht.trans (IsSubrepresentation.of_equiv (refinementEquiv B D)).isSubquotient

end FiniteGeneralLinear.ModularCuspidalData
