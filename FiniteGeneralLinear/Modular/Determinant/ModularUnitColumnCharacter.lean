module

public import FiniteGeneralLinear.ParabolicInduction.Mackey.UnitColumnRows
public import FiniteGeneralLinear.Modular.Jacquet.ModularUnsplitCellInduction
public import FiniteGeneralLinear.FiniteGroup.Mackey.CoinductionMackeyPieceSpace
public import FiniteGeneralLinear.FiniteGroup.Induction.CoinductionCentralRestriction
public import FiniteGeneralLinear.FiniteGroup.TensorFamilies.TensorFamilySingleSubquotient
public import FiniteGeneralLinear.FiniteGroup.Constituents.SubquotientIrreducible

/-!
# Detecting an original cuspidal character from a unit Mackey column

On an unsplit general-linear Mackey cell, a unit column contains an entire
original row. Its row section has central image in the column Levi.
Evaluation of the cell induction on this central subgroup retains every
irreducible subquotient in the original inducing coefficients. The column
determinant is the original row determinant, and contraction of the other
tensor positions then detects the actual original rank-one cuspidal label.

The argument follows the support contradiction used for positive zeta
orbits. It uses subquotients throughout and is valid for modular coefficients.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

namespace ParameterMatrix

variable {F k V W : Type*} [Field F] [Finite F] [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [Nontrivial W]
  {n : ℕ} {μ ν : Composition n} (A : ParameterMatrix μ ν)
  (hA : ∀ i, ∃! j, 0 < A i j)
  (τ : Representation k (LeviGroup (F := F) μ) V)
  (δ : Representation k (LeviGroup (F := F) ν) W)
  (i : Fin μ.length) (j : Fin ν.length) (hij : 0 < A i j)
  (hj : ν.blocksFun j = 1) (α : Fˣ →* kˣ)
  (hδ : ∀ g : LeviGroup (F := F) ν, (∀ c, c ≠ j → g c = 1) →
    ∀ w, δ g w = (determinantCharacter α (ν.blocksFun j) (g j) : k) • w)

include hA hij hj hδ in
/-- A determinant character on a unit column of the unsplit induction
occurs in the coefficients restricted to the corresponding original row. -/
theorem determinant_subquotient_row_of_unit_column_induction
    (hsub : IsSubquotient δ
      (Representation.coind
        (MonoidHom.piMap (fun c => (A.columnDecomposition c).parabolic.subtype))
        (τ.comp (A.rowLevi.comp A.columnProductSection)))) :
    IsSubquotient (characterRepresentation (determinantCharacter α (μ.blocksFun i)))
      (τ.comp (MonoidHom.mulSingle (fun r => GeneralLinear (μ.blocksFun r) F) i)) := by
  let φ := MonoidHom.piMap (fun c => (A.columnDecomposition c).parabolic (F := F) |>.subtype)
  let ψ := A.singleRowColumnSection (F := F) hA i
  let χ := determinantCharacter α (μ.blocksFun i)
  let δ' := δ.comp (φ.comp ψ)
  have hscalar (g : GeneralLinear (μ.blocksFun i) F) (w : W) :
      δ' g w = (χ g : k) • w := by
    change δ (fun c => (ψ g c).val) w = _
    rw [hδ _ (fun c hc => A.singleRowColumnSection_other_column hA i j hij g c hc) w]
    rw [A.singleRowColumnSection_determinant hA i j hij α g]
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  let T := (characterSpaceHomEquiv δ' χ).symm
    ⟨w, (mem_characterSpace δ' χ w).mpr (fun g => hscalar g w)⟩
  have hT : Function.Injective T := by
    change Function.Injective (fun a : k => a • w)
    exact smul_left_injective k hw
  have hχ : IsSubquotient (characterRepresentation χ)
      ((Representation.coind φ (τ.comp (A.rowLevi.comp A.columnProductSection))).comp
        (φ.comp ψ)) :=
    (show IsSubrepresentation (characterRepresentation χ) δ' from ⟨T, hT⟩).isSubquotient.trans
      (hsub.comp (φ.comp ψ))
  have h := irreducible_subquotient_coindCentralRestriction φ ψ
    (τ.comp (A.rowLevi.comp A.columnProductSection))
    (A.singleRowColumnSection_central hA i j hij hj) (characterRepresentation χ) hχ
  have he : (τ.comp (A.rowLevi.comp A.columnProductSection)).comp ψ =
      τ.comp (MonoidHom.mulSingle (fun r => GeneralLinear (μ.blocksFun r) F) i) := by
    apply MonoidHom.ext
    intro g
    change τ (A.rowLevi (A.columnProductSection (A.singleRowColumnSection hA i g))) = _
    rw [A.rowLevi_singleRowColumnSection]
    rfl
  rwa [he] at h

include hA hij hj hδ in
/-- The same character comparison for the actual Jacquet Mackey cell,
using its verified equivalence with column-parabolic induction. -/
theorem determinant_subquotient_row_of_unit_column_cell
    (hsub : IsSubquotient δ (coindJacquetPieceRepresentation (parabolic (F := F) μ).subtype
        (parabolic ν) (leviProjection ν) (leviProjection_surjective ν)
        (τ.comp (leviProjection μ))
        (DoubleCoset.mk (parabolic (F := F) μ).subtype.range
          (parabolic ν) A.representative))) :
    IsSubquotient (characterRepresentation (determinantCharacter α (μ.blocksFun i)))
      (τ.comp (MonoidHom.mulSingle (fun r => GeneralLinear (μ.blocksFun r) F) i)) := by
  let : AddCommGroup (Representation.coindV (parabolic (F := F) μ).subtype
      (τ.comp (leviProjection μ))) := Module.addCommMonoidToAddCommGroup k
  let : AddCommGroup (coindJacquetSpace (parabolic (F := F) μ).subtype
      (parabolic ν) (leviProjection ν) (τ.comp (leviProjection μ))) :=
    Module.addCommMonoidToAddCommGroup k
  apply A.determinant_subquotient_row_of_unit_column_induction hA τ δ i j hij hj α hδ
  exact hsub.trans
    (IsSubrepresentation.of_equiv (A.unsplitCoindJacquetInductionEquiv hA τ)).isSubquotient

variable {U : Fin μ.length → Type*}
  [∀ r, AddCommGroup (U r)] [∀ r, Module k (U r)] [∀ r, Module.Finite k (U r)]

include hA hij hj hδ in
/-- Contracting the other tensor positions identifies the determinant
subquotient in the selected original factor itself. The factor family is
kept abstract so this comparison does not unfold concrete cuspidal labels. -/
theorem determinant_subquotient_factor_of_unit_column_cell
    (ρ : ∀ r, Representation k (GeneralLinear (μ.blocksFun r) F) (U r))
    (hsub : IsSubquotient δ (coindJacquetPieceRepresentation (parabolic (F := F) μ).subtype
        (parabolic ν) (leviProjection ν) (leviProjection_surjective ν)
        ((externalTensorFamily ρ).comp (leviProjection μ))
        (DoubleCoset.mk (parabolic (F := F) μ).subtype.range
          (parabolic ν) A.representative))) :
    IsSubquotient (characterRepresentation (determinantCharacter α (μ.blocksFun i))) (ρ i) := by
  have h := A.determinant_subquotient_row_of_unit_column_cell hA
    (externalTensorFamily ρ) δ i j hij hj α hδ hsub
  exact irreducible_subquotient_tensorFamily_single ρ i
    (characterRepresentation (determinantCharacter α (μ.blocksFun i))) h

include hA hj hδ in
/-- An abstract consequence of a determinant factor follows from a unit
Mackey column. Row selection and tensor contraction stay in this generic
theorem, so applications can supply their original-label conclusion without
specializing the large dependent cell calculation. -/
theorem unit_column_cell_implies
    (ρ : ∀ r, Representation k (GeneralLinear (μ.blocksFun r) F) (U r))
    (P : Prop) (hP : ∀ r, IsSubquotient
      (characterRepresentation (determinantCharacter α (μ.blocksFun r))) (ρ r) → P)
    (hsub : IsSubquotient δ (coindJacquetPieceRepresentation (parabolic (F := F) μ).subtype
        (parabolic ν) (leviProjection ν) (leviProjection_surjective ν)
        ((externalTensorFamily ρ).comp (leviProjection μ))
        (DoubleCoset.mk (parabolic (F := F) μ).subtype.range
          (parabolic ν) A.representative))) : P := by
  obtain ⟨r, hr, _⟩ := A.exists_unit_row_of_unit_column hA j hj
  exact hP r (A.determinant_subquotient_factor_of_unit_column_cell hA δ r j hr hj α hδ ρ hsub)

end ParameterMatrix

end FiniteGeneralLinear
