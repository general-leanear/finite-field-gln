module

public import FiniteGeneralLinear.ParabolicInduction.Mackey.CoinductionCellLevi
public import FiniteGeneralLinear.FiniteGroup.Jacquet.SurjectiveJacquetTrivial
public import FiniteGeneralLinear.FiniteGroup.Representations.RepresentationLiftEquivalence
public import FiniteGeneralLinear.FiniteGroup.Induction.InductionRelabeling

/-!
# Inducing coefficients on an unsplit general-linear Mackey cell

When each cuspidal row lies in one column, the actual column Levi kernel
acts trivially on the original inducing representation. Its Jacquet
restriction therefore retains the entire coefficient space. The column
section identifies the descended action with the original row action,
and the actual Mackey induction becomes induction from the product of
the column parabolics. No semisimplicity or characteristic restriction
is used in these representation equivalences.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.ParameterMatrix

variable {F k V : Type*} [Field F] [Field k] [AddCommGroup V] [Module k V]
  {n : ℕ} {μ ν : Composition n} (A : ParameterMatrix μ ν)
  (hA : ∀ i, ∃! j, 0 < A i j) (τ : Representation k (LeviGroup (F := F) μ) V)

/-- The actual inducing representation on the cell Levi image, pulled
back to the column parabolics, is the original representation read through
their explicit row action. -/
def unsplitCoindLeviCoefficientsEquiv :
    Representation.Equiv
      ((coindOrbitLeviInducingRepresentation (parabolic (F := F) μ).subtype
        Subtype.val_injective (parabolic ν) (leviProjection ν) A.representative
        (τ.comp (leviProjection μ))).comp A.coindLeviColumnEquiv.toMonoidHom)
      (τ.comp (A.rowLevi.comp A.columnProductSection)) := by
  let S := coindOrbitRightStabilizer (parabolic (F := F) μ).subtype (parabolic ν) A.representative
  let η := subgroupImageMap (leviProjection ν) S
  let f := coindOrbitStabilizerToSource (parabolic (F := F) μ).subtype
    Subtype.val_injective (parabolic ν) A.representative
  let ρ := (τ.comp (leviProjection μ)).comp f
  have htriv (u : η.ker) : ρ u.val = 1 := by
    have hu : leviProjection ν u.val.val = 1 := congrArg Subtype.val u.property
    change τ (leviProjection μ (f u.val)) = 1
    rw [A.coindStabilizer_kernel_rowLevi_eq_one hA u.val hu, map_one]
  let e := surjectiveJacquetInflationEquivOfTrivialKernel η
    (subgroupImageMap_surjective (leviProjection ν) S) ρ htriv
  refine representationCompEquivOfLifts η A.coindLeviColumnEquiv.toMonoidHom
    _ ρ _ e ?_
  intro p
  refine ⟨A.toCoindStabilizer (A.columnProductSection p), A.coindLeviColumnEquiv_section p, ?_⟩
  change τ (leviProjection μ (f (A.toCoindStabilizer (A.columnProductSection p)))) =
    τ (A.rowLevi (A.columnProductSection p))
  rw [A.toCoindStabilizer_source]
  rfl

/-- Induction of the actual unsplit cell coefficients is induction
from the explicit product of column parabolics with the original row
coefficient action. -/
def unsplitCoindLeviInductionEquiv :
    Representation.Equiv
      (induced
        (coindOrbitLeviImage (parabolic (F := F) μ).subtype (parabolic ν)
          (leviProjection ν) A.representative)
        (coindOrbitLeviInducingRepresentation (parabolic (F := F) μ).subtype
          Subtype.val_injective (parabolic ν) (leviProjection ν) A.representative
          (τ.comp (leviProjection μ))))
      (Representation.coind
        (MonoidHom.piMap (fun j => (A.columnDecomposition j).parabolic.subtype))
        (τ.comp (A.rowLevi.comp A.columnProductSection))) :=
  (coindDomainEquiv A.coindLeviColumnEquiv _ _).trans
    (coindEquiv _ (A.unsplitCoindLeviCoefficientsEquiv hA τ))

/-- The Jacquet Mackey summand itself has the same column-parabolic
induction model once its original rows are unsplit. -/
def unsplitCoindJacquetInductionEquiv :
    letI : AddCommGroup (Representation.coindV (parabolic (F := F) μ).subtype
        (τ.comp (leviProjection μ))) := Module.addCommMonoidToAddCommGroup k
    let AJ := coindOrbitJacquetProjection (parabolic (F := F) μ).subtype
      (parabolic ν) (leviProjection ν) (leviProjection_surjective ν)
      (τ.comp (leviProjection μ))
      (DoubleCoset.mk (parabolic (F := F) μ).subtype.range (parabolic ν) A.representative)
    AJ.range.toRepresentation.Equiv
      (Representation.coind
        (MonoidHom.piMap (fun j => (A.columnDecomposition j).parabolic.subtype))
        (τ.comp (A.rowLevi.comp A.columnProductSection))) := by
  let : AddCommGroup (Representation.coindV (parabolic (F := F) μ).subtype
      (τ.comp (leviProjection μ))) := Module.addCommMonoidToAddCommGroup k
  exact (coindOrbitJacquetInductionEquiv (parabolic (F := F) μ).subtype
    Subtype.val_injective (parabolic ν) (leviProjection ν) (leviProjection_surjective ν)
    A.representative (τ.comp (leviProjection μ))).trans
      (A.unsplitCoindLeviInductionEquiv hA τ)

end FiniteGeneralLinear.ParameterMatrix
