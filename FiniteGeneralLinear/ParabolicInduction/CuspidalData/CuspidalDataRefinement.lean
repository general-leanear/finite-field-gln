module

public import FiniteGeneralLinear.ParabolicInduction.CuspidalData.CuspidalData
public import FiniteGeneralLinear.ParabolicInduction.Products.ParabolicAssociativity
public import FiniteGeneralLinear.ParabolicInduction.Products.RefinementTensor

/-!
# Flattening cuspidal inducing data

Induction in stages turns a cuspidal product in each coarse block into one
cuspidal product in the ambient general linear group.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.CuspidalData

variable {F k : Type*} [Field F] [Field k] {n : ℕ}
  (B : BlockDecomposition n) (D : ∀ i, CuspidalData F k (B.size i))

/-- Flatten a family of cuspidal inducing data in the coarse blocks. -/
abbrev refine : CuspidalData F k n where
  blocks := B.refine (fun i => (D i).blocks)
  positive a := (D (B.refinementOrder (fun i => (D i).blocks) a).1).positive _
  characters a := (D (B.refinementOrder (fun i => (D i).blocks) a).1).characters _
  cuspidal a := (D (B.refinementOrder (fun i => (D i).blocks) a).1).cuspidal _

variable [Finite F] [CharZero k] [IsAlgClosed k]

/-- Regrouping the cuspidal tensor factors gives an actual equivalence. -/
def refinementTensorEquiv :
    Representation.Equiv
      ((externalTensorFamily (fun i => externalTensorFamily (D i).factors)).comp
        (B.refinementLeviEquiv (fun i => (D i).blocks)).toMonoidHom)
      (externalTensorFamily (refine B D).factors) :=
  B.refinementTensorEquivModular (fun i => (D i).blocks) (fun i j => (D i).factors j)

/-- Flattening cuspidal induction in stages gives an equivalent representation. -/
def refinementEquiv :
    Representation.Equiv (B.induction (externalTensorFamily (fun i => (D i).induced)))
      (refine B D).induced :=
  (B.inductionRefinementEquiv (fun i => (D i).blocks)
    (fun i => externalTensorFamily (D i).factors)).trans
    (coindEquiv (refine B D).blocks.parabolic.subtype
      (representationCompEquiv (refine B D).blocks.projection (refinementTensorEquiv B D)))

variable {V : Fin B.length → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

omit [CharZero k] [IsAlgClosed k] in
/-- Replacing each block factor by a containing cuspidal product preserves containment.

Reference: Carmon2023, §5.1, branching tables (5.1)–(5.2), and
Lemmas 5.2–5.4 (cuspidal Speh and
Steinberg induction).
-/
theorem supports_induction (ρ : ∀ i, Representation k (GeneralLinear (B.size i) F) (V i))
    (h : ∀ i, (D i).Supports (ρ i)) :
    (refine B D).Supports
      (V := InducedSpace B.parabolic ((externalTensorFamily ρ).comp B.projection))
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

end FiniteGeneralLinear.CuspidalData
