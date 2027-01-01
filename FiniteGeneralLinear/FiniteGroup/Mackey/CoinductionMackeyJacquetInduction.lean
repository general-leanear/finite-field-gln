module

public import FiniteGeneralLinear.FiniteGroup.Mackey.CoinductionMackeyJacquetPiece
public import FiniteGeneralLinear.FiniteGroup.Jacquet.InductionSurjectiveJacquet
public import FiniteGeneralLinear.FiniteGroup.Mackey.CoinductionMackeyConstituents

/-!
# Induction description of a Jacquet Mackey piece

A double-coset summand of a Jacquet-restricted coinduced representation is
induced from the image in the quotient of the relevant conjugate intersection.
The inducing representation is the Jacquet restriction along that intersection.
This description is valid in arbitrary characteristic.
-/

@[expose] public section

noncomputable section
namespace FiniteGeneralLinear

variable {k G H L V : Type*} [Field k] [Group G] [Group H] [Group L]
  [AddCommGroup V] [Module k V]

/-- The image in the Levi quotient of the conjugate intersection subgroup. -/
def coindOrbitLeviImage (φ : H →* G) (Q : Subgroup G) (ψ : Q →* L) (w : G) :
    Subgroup L := (coindOrbitRightStabilizer φ Q w).map ψ

/-- The Jacquet restriction of the inducing representation on the intersection. -/
def coindOrbitLeviInducingRepresentation (φ : H →* G) (hφ : Function.Injective φ)
    (Q : Subgroup G) (ψ : Q →* L) (w : G) (τ : Representation k H V) :=
  surjectiveJacquet (subgroupImageMap ψ (coindOrbitRightStabilizer φ Q w))
    (subgroupImageMap_surjective ψ (coindOrbitRightStabilizer φ Q w))
    (τ.comp (coindOrbitStabilizerToSource φ hφ Q w))

/-- A Jacquet Mackey piece is induced from the image of the intersection. -/
def coindOrbitJacquetInductionEquiv (φ : H →* G) (hφ : Function.Injective φ)
    (Q : Subgroup G) (ψ : Q →* L) (hψ : Function.Surjective ψ)
    (w : G) (τ : Representation k H V) :
    letI : AddCommGroup (Representation.coindV φ τ) := Module.addCommMonoidToAddCommGroup k
    let AJ := coindOrbitJacquetProjection φ Q ψ hψ τ (DoubleCoset.mk φ.range Q w)
    AJ.range.toRepresentation.Equiv
      (induced (coindOrbitLeviImage φ Q ψ w)
        (coindOrbitLeviInducingRepresentation φ hφ Q ψ w τ)) := by
  let : AddCommGroup (Representation.coindV φ τ) := Module.addCommMonoidToAddCommGroup k
  let S := coindOrbitRightStabilizer φ Q w
  let δ := τ.comp (coindOrbitStabilizerToSource φ hφ Q w)
  let e₁ := coindOrbitJacquetPieceEquiv φ hφ Q ψ hψ w τ
  let e₂ := inducedSurjectiveJacquetEquiv ψ hψ S δ
  exact e₁.trans e₂

/-- The same description for a double coset, using its chosen representative. -/
def coindOrbitJacquetInductionEquivOfCoset (φ : H →* G) (hφ : Function.Injective φ)
    (Q : Subgroup G) (ψ : Q →* L) (hψ : Function.Surjective ψ)
    (q : DoubleCoset.Quotient (φ.range : Set G) Q) (τ : Representation k H V) :
    letI : AddCommGroup (Representation.coindV φ τ) := Module.addCommMonoidToAddCommGroup k
    let AJ := coindOrbitJacquetProjection φ Q ψ hψ τ q
    AJ.range.toRepresentation.Equiv
      (induced (coindOrbitLeviImage φ Q ψ q.out)
        (coindOrbitLeviInducingRepresentation φ hφ Q ψ q.out τ)) := by
  let : AddCommGroup (Representation.coindV φ τ) := Module.addCommMonoidToAddCommGroup k
  let e := coindOrbitJacquetInductionEquiv φ hφ Q ψ hψ q.out τ
  rw [DoubleCoset.out_eq' q] at e
  exact e

variable {W : Type*} [AddCommGroup W] [Module k W]

/-- A subquotient of a Jacquet Mackey piece occurs in the corresponding
induction from the image of its intersection subgroup. -/
theorem coindOrbitJacquetSubquotientInduced (φ : H →* G) (hφ : Function.Injective φ)
    (Q : Subgroup G) (ψ : Q →* L) (hψ : Function.Surjective ψ)
    (q : DoubleCoset.Quotient (φ.range : Set G) Q) (τ : Representation k H V)
    (α : Representation k L W)
    (hα : letI : AddCommGroup (Representation.coindV φ τ) :=
        Module.addCommMonoidToAddCommGroup k
      letI : AddCommGroup (coindJacquetSpace φ Q ψ τ) := Module.addCommMonoidToAddCommGroup k
      IsSubquotient α (coindOrbitJacquetProjection φ Q ψ hψ τ q).range.toRepresentation) :
    IsSubquotient α (induced (coindOrbitLeviImage φ Q ψ q.out)
      (coindOrbitLeviInducingRepresentation φ hφ Q ψ q.out τ)) := by
  let : AddCommGroup (Representation.coindV φ τ) := Module.addCommMonoidToAddCommGroup k
  let : AddCommGroup (coindJacquetSpace φ Q ψ τ) := Module.addCommMonoidToAddCommGroup k
  let e := coindOrbitJacquetInductionEquivOfCoset φ hφ Q ψ hψ q τ
  exact hα.trans (IsSubquotient.of_surjective e.symm.toIntertwiningMap e.symm.surjective)

end FiniteGeneralLinear
