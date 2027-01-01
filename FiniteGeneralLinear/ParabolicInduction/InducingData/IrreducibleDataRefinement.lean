module

public import FiniteGeneralLinear.ParabolicInduction.InducingData.IrreducibleInducingData
public import FiniteGeneralLinear.ParabolicInduction.Products.ParabolicAssociativity
public import FiniteGeneralLinear.ParabolicInduction.Products.RefinementTensor

/-! # Induction in stages with arbitrary irreducible factors

This is the refinement argument of thesis Proposition 3.3, retaining a
possibly noncuspidal irreducible factor as needed in Lemma 5.4.

## References

- Carmon2023, §5.1, branching tables (5.1)–(5.2), and Lemmas 5.2–5.4
(cuspidal Speh and Steinberg
  induction).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.IrreducibleInducingData

variable {F K : Type*} [Field F] [Field K] {n : ℕ}
  (B : BlockDecomposition n) (D : ∀ i, IrreducibleInducingData F K (B.size i))

/-- Flatten a family of irreducible inducing data by refining every coarse block. -/
abbrev refine : IrreducibleInducingData F K n where
  blocks := B.refine (fun i => (D i).blocks)
  positive a := (D (B.refinementOrder (fun i => (D i).blocks) a).1).positive _
  characters a := (D (B.refinementOrder (fun i => (D i).blocks) a).1).characters _

variable [Finite F] [CharZero K] [IsAlgClosed K]

/-- Identify the nested tensor product of inducing factors with the tensor product for the refined
data. -/
def refinementTensorEquiv :
    Representation.Equiv
      ((externalTensorFamily (fun i => externalTensorFamily (D i).factors)).comp
        (B.refinementLeviEquiv (fun i => (D i).blocks)).toMonoidHom)
      (externalTensorFamily (refine B D).factors) :=
  B.refinementTensorEquivModular (fun i => (D i).blocks) (fun i j => (D i).factors j)

/-- The equivalence is constructed on the original induced-function spaces. -/
def refinementEquiv :
    Representation.Equiv (B.induction (externalTensorFamily (fun i => (D i).induced)))
      (refine B D).induced :=
  (B.inductionRefinementEquiv (fun i => (D i).blocks)
    (fun i => externalTensorFamily (D i).factors)).trans
    (coindEquiv (refine B D).blocks.parabolic.subtype
      (representationCompEquiv (refine B D).blocks.projection (refinementTensorEquiv B D)))

variable {V : Fin B.length → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

omit [CharZero K] [IsAlgClosed K] in
/-- Replacing factors by containing products preserves the selected ambient constituent. -/
theorem induction_subrepresentation
    (ρ : ∀ i, Representation K (GeneralLinear (B.size i) F) (V i))
    (h : ∀ i, IsSubrepresentation (V := V i) (W := (D i).Space) (ρ i) (D i).induced) :
    IsSubrepresentation
      (V := InducedSpace B.parabolic ((externalTensorFamily ρ).comp B.projection))
      (W := (refine B D).Space) (B.induction (externalTensorFamily ρ)) (refine B D).induced := by
  let M := InducedSpace (k := K) (V := PiTensorProduct K (fun i => (D i).Space)) B.parabolic
    ((externalTensorFamily (fun i => (D i).induced)).comp B.projection)
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup K
  let : Module K M := M.module
  exact IsSubrepresentation.trans
    (U := InducedSpace B.parabolic ((externalTensorFamily ρ).comp B.projection))
    (V := M) (W := (refine B D).Space)
    (((IsSubrepresentation.externalTensorFamily (V := V) (W := fun i => (D i).Space) h).comp
      B.projection).coind (V := PiTensorProduct K V)
        (W := PiTensorProduct K (fun i => (D i).Space)) B.parabolic.subtype)
    (IsSubrepresentation.of_equiv (V := M) (W := (refine B D).Space) (refinementEquiv B D))

omit [CharZero K] [IsAlgClosed K] in
/-- Embeddings of the individual inducing factors induce an embedding into the refined
induction. -/
theorem induction_subrepresentation_bundled
    (ρ : ∀ i, Representation K (GeneralLinear (B.size i) F) (V i))
    (h : ∀ i, IsSubrepresentation (ρ i) (D i).inducedRep.ρ) :
    IsSubrepresentation (B.induction (externalTensorFamily ρ)) (refine B D).inducedRep.ρ :=
  induction_subrepresentation B D ρ h

end FiniteGeneralLinear.IrreducibleInducingData
