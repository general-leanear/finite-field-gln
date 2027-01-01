module

public import FiniteGeneralLinear.ParabolicInduction.CuspidalData.CuspidalConstituents
public import FiniteGeneralLinear.ParabolicInduction.Blocks.BlockPermutations
public import FiniteGeneralLinear.LinearAlgebra.BlockUnits
public import FiniteGeneralLinear.FiniteGroup.Representations.RepresentationConjugation

/-!
# Cuspidality under relabeling of matrix coordinates

An equivalence of finite coordinate sets preserves cuspidality. After
identifying their dimensions, the matrix relabeling is conjugation by
the corresponding permutation matrix. Its pullback representation is
therefore explicitly equivalent to the original representation.
The argument works in every coefficient characteristic.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F k V : Type*} [Field F] [Field k] [AddCommGroup V] [Module k V]
  {m n : ℕ}

/-- Relabeling the finite row and column coordinates preserves cuspidality,
including when their equal dimensions have different expressions. -/
theorem IsCuspidal.matrixReindex (e : Fin m ≃ Fin n)
    (ρ : Representation k (GeneralLinear n F) V) (hρ : IsCuspidal ρ) :
    IsCuspidal (ρ.comp (matrixUnitReindex e).toMonoidHom) := by
  have hmn : m = n := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  subst n
  apply hρ.of_equiv
  apply representationCompConjugateEquiv ρ (MonoidHom.id _) _ (permutationMatrix e)⁻¹
  intro g
  rw [inv_inv]
  apply Units.ext
  change g.val.submatrix e.symm e.symm =
    (permutationMatrix e).val * g.val * ((permutationMatrix e)⁻¹).val
  rw [← map_inv permutationMatrix, permutationMatrix_conjugate]

end FiniteGeneralLinear
