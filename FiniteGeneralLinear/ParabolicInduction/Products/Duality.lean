module

public import FiniteGeneralLinear.ParabolicInduction.InducingData.IrreducibleInducingData
public import FiniteGeneralLinear.ParabolicInduction.InducingData.IrreducibleDegreeTransport
public import FiniteGeneralLinear.ParabolicInduction.CuspidalData.CuspidalDuality
public import FiniteGeneralLinear.FiniteGroup.Duality.IrreducibleDuality
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorDuality

/-! # Contragredients of actual parabolic products

Duality commutes with the finite-group induced-function construction,
the Levi projection, and the external tensor product. Thus it preserves
the ordered factors of a parabolic product, replacing each by its dual.

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F K : Type*} [Field F] [Finite F] [Field K] {n : ℕ}

namespace BlockDecomposition

variable (D : BlockDecomposition n) {V : Fin D.length → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)]

/-- Identify the dual of a parabolic tensor-product induction with the induction of the dual
factors, using the actual coset and tensor pairings in arbitrary characteristic. -/
def inductionDualEquiv
    (π : ∀ i, Representation K (GeneralLinear (D.size i) F) (V i)) :
    (D.induction (externalTensorFamily π)).dual.Equiv
      (D.induction (externalTensorFamily (fun i => (π i).dual))) := by
  let U := Module.Dual K (PiTensorProduct K V)
  let W := PiTensorProduct K (fun i => Module.Dual K (V i))
  let e := externalTensorFamilyDualEquiv π
  let u := inducedDualEquiv D.parabolic ((externalTensorFamily π).comp D.projection)
  have t : Representation.Equiv (Representation.dual ((externalTensorFamily π).comp D.projection))
      ((externalTensorFamily (fun i => (π i).dual)).comp D.projection) := by
    rw [representation_dual_comp]
    exact representationCompEquiv (V := U) (W := W) D.projection e
  exact u.trans (coindEquiv (V := U) (W := W) D.parabolic.subtype t)

end BlockDecomposition

variable [CharZero K]

namespace IrreducibleCharacter

variable [IsAlgClosed K]

omit [Finite F] [CharZero K] [IsAlgClosed K] in
theorem dual_degreeEquiv {a b : ℕ} (h : a = b)
    (χ : IrreducibleCharacter K (GeneralLinear a F)) :
    (irreducibleDegreeEquiv h χ).dual = irreducibleDegreeEquiv h χ.dual := by
  subst b
  rfl

omit [IsAlgClosed K] in
theorem dual_isCuspidal (χ : IrreducibleCharacter K (GeneralLinear n F))
    (hc : IsCuspidal χ.representation) : IsCuspidal χ.dual.representation :=
  hc.dual.of_equiv χ.dualRepresentationEquiv.symm

end IrreducibleCharacter

namespace IrreducibleInducingData

variable [IsAlgClosed K]

/-- Take the contragredient of every irreducible inducing factor, retaining its block
coordinates. -/
def dual (D : IrreducibleInducingData F K n) : IrreducibleInducingData F K n where
  blocks := D.blocks
  positive := D.positive
  characters i := (D.characters i).dual

/-- Identify the dual of the induced representation with the representation induced from the dual
data. -/
def dualInductionEquiv (D : IrreducibleInducingData F K n) :
    D.inducedRep.ρ.dual.Equiv D.dual.inducedRep.ρ := by
  let U := PiTensorProduct K (fun i => Module.Dual K (Fin (D.characters i).dimension → K))
  let W := PiTensorProduct K (fun i : Fin D.blocks.length =>
    Fin (D.characters i).dual.dimension → K)
  let : AddCommGroup U := Module.addCommMonoidToAddCommGroup K
  let : AddCommGroup W := Module.addCommMonoidToAddCommGroup K
  let e := Classical.choice ((representation_equiv_iff_character_eq
    (G := D.blocks.Levi (F := F)) (V := U) (W := W)
    (externalTensorFamily (fun i => (D.factors i).dual))
      (externalTensorFamily D.dual.factors)).mpr (by
        funext g
        erw [externalTensorFamily_character, externalTensorFamily_character]
        apply Finset.prod_congr rfl
        intro i _
        exact congrFun (Representation.char_iso (D.characters i).dualRepresentationEquiv).symm
          (g i)))
  exact (D.blocks.inductionDualEquiv D.factors).trans
    (coindEquiv (V := U) (W := W) D.blocks.parabolic.subtype
      (representationCompEquiv (V := U) (W := W) D.blocks.projection e))

end IrreducibleInducingData

namespace CuspidalData

variable [IsAlgClosed K]

/-- Take the contragredient of every cuspidal inducing factor, preserving cuspidality and block
coordinates. -/
def dual (D : CuspidalData F K n) : CuspidalData F K n where
  blocks := D.blocks
  positive := D.positive
  characters i := (D.characters i).dual
  cuspidal i := (D.characters i).dual_isCuspidal (D.cuspidal i)

/-- Identify induction from the dual cuspidal data with the dual of the original induction. -/
def dualInductionEquiv (D : CuspidalData F K n) : D.induced.dual.Equiv D.dual.induced :=
  (IrreducibleInducingData.ofCuspidal D).dualInductionEquiv

end CuspidalData

end FiniteGeneralLinear
