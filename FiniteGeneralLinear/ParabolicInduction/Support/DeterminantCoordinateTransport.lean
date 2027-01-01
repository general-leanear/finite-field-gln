module

public import FiniteGeneralLinear.ParabolicInduction.CuspidalData.CuspidalInverseTranspose
public import FiniteGeneralLinear.ParabolicInduction.Support.DeterminantTwist
public import FiniteGeneralLinear.LinearAlgebra.BlockUnits
public import FiniteGeneralLinear.FiniteGroup.Representations.RepresentationLiftEquivalence

/-!
# Recovering determinant factors through coordinate changes

A determinant representation identified after a matrix-coordinate change
is already that determinant representation in the original coordinates.
For inverse conjugate transpose, recovering the original representation
instead inverts and conjugates the scalar character. These statements
concern actual representation equivalences in arbitrary characteristic.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F k V : Type*} [Field F] [Field k] [AddCommGroup V] [Module k V]
  {m n : ℕ}

/-- Simultaneous reindexing of matrix rows and columns preserves the
unit-valued determinant. -/
theorem matrixUnitReindex_det (e : Fin m ≃ Fin n) (g : GeneralLinear m F) :
    Matrix.GeneralLinearGroup.det (matrixUnitReindex e g) = Matrix.GeneralLinearGroup.det g := by
  apply Units.ext
  exact Matrix.det_reindex_self e g.val

/-- Transport a determinant equivalence along an equality of matrix degrees. -/
def determinantEquivDegreeTransport (h : m = n)
    (ρ : Representation k (GeneralLinear n F) V) (α : Fˣ →* kˣ)
    (e : ρ.Equiv (characterRepresentation (determinantCharacter α n))) :
    Representation.Equiv (ρ.comp (generalLinearCongr h).toMonoidHom)
      (characterRepresentation (determinantCharacter α m)) := by
  subst n
  exact e

/-- Recover a determinant equivalence before equality transport of the
matrix degree. -/
def determinantEquivOfDegreeTransport (h : m = n)
    (ρ : Representation k (GeneralLinear n F) V) (α : Fˣ →* kˣ)
    (e : Representation.Equiv (ρ.comp (generalLinearCongr h).toMonoidHom)
      (characterRepresentation (determinantCharacter α m))) :
    ρ.Equiv (characterRepresentation (determinantCharacter α n)) := by
  subst n
  exact e

/-- Recover a determinant equivalence before changing matrix coordinates. -/
def determinantEquivOfMatrixReindex (r : Fin m ≃ Fin n)
    (ρ : Representation k (GeneralLinear n F) V) (α : Fˣ →* kˣ)
    (e : Representation.Equiv (ρ.comp (matrixUnitReindex r).toMonoidHom)
      (characterRepresentation (determinantCharacter α m))) :
    ρ.Equiv (characterRepresentation (determinantCharacter α n)) := by
  refine representationCompEquivOfLifts (matrixUnitReindex r).toMonoidHom
    (MonoidHom.id _) ρ _ _ e ?_
  intro g
  refine ⟨(matrixUnitReindex r).symm g, (matrixUnitReindex r).apply_symm_apply g, ?_⟩
  have hd := matrixUnitReindex_det r ((matrixUnitReindex r).symm g)
  rw [MulEquiv.apply_symm_apply] at hd
  apply LinearMap.ext
  intro x
  simp only [characterRepresentation_apply, determinantCharacter, MonoidHom.comp_apply,
    hd]

/-- Recovering a determinant equivalence through inverse conjugate
transpose inverts and conjugates its scalar character. -/
def determinantEquivOfConjugateInverseTranspose (σ : F →+* F)
    (hσ : Function.Involutive σ) (ρ : Representation k (GeneralLinear n F) V)
    (α : Fˣ →* kˣ)
    (e : Representation.Equiv (ρ.comp (conjugateInverseTranspose σ hσ).toMonoidHom)
      (characterRepresentation (determinantCharacter α n))) :
    ρ.Equiv (characterRepresentation
      (determinantCharacter (α.comp (Units.map σ.toMonoidHom))⁻¹ n)) := by
  refine representationCompEquivOfLifts (conjugateInverseTranspose σ hσ).toMonoidHom
    (MonoidHom.id _) ρ _ _ e ?_
  intro g
  refine ⟨conjugateInverseTranspose σ hσ g, conjugateInverseTranspose_twice σ hσ g, ?_⟩
  apply LinearMap.ext
  intro x
  simp only [characterRepresentation_apply, determinantCharacter, MonoidHom.comp_apply,
    conjugateInverseTranspose_det, map_inv, MonoidHom.inv_apply]

end FiniteGeneralLinear
