module

public import FiniteGeneralLinear.Modular.Jacquet.ModularMatchingCells
public import FiniteGeneralLinear.Modular.Determinant.ModularDeterminantInduction
public import FiniteGeneralLinear.Modular.Jacquet.ModularParabolicAdjunction
public import FiniteGeneralLinear.FiniteGroup.Constituents.SubquotientJacquet
public import FiniteGeneralLinear.FiniteGroup.Jacquet.SplitJacquet

/-!
# Determinant constituents on complete-flag Bruhat cells

Jacquet restriction of a determinant constituent to the complete-flag
Levi is its product of determinant characters. Exactness preserves the
subquotient, and the proved double-coset decomposition selects one actual
Jacquet cell. If the inducing blocks also have size one, its Bruhat table
is a matching. Evaluation on that cell places the determinant character
in the original inducing representation. Conjugacy invariance of the
ambient determinant verifies the character under the cell's Levi maps.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F k : Type*} [Field F] [Field k] {n : ℕ} {μ ν : Composition n}

/-- The two block determinant characters agree on a parabolic
intersection, since its column action is conjugate to its row action. -/
theorem ParameterMatrix.uniformDeterminantLeviCharacter_eq
    (A : ParameterMatrix μ ν) (α : Fˣ →* kˣ) (g : A.intersection (F := F)) :
    uniformDeterminantLeviCharacter (BlockDecomposition.ofComposition ν) α (A.columnLevi g) =
      uniformDeterminantLeviCharacter (BlockDecomposition.ofComposition μ) α (A.rowLevi g) := by
  have hr := DFunLike.congr_fun
    ((BlockDecomposition.ofComposition μ).determinantCharacter_projection α) (A.rowInclusion g)
  have hc := DFunLike.congr_fun
    ((BlockDecomposition.ofComposition ν).determinantCharacter_projection α) (A.columnInclusion g)
  change determinantCharacter α n g.val =
    uniformDeterminantLeviCharacter (BlockDecomposition.ofComposition μ) α (A.rowLevi g) at hr
  change determinantCharacter α n (A.representative⁻¹ * g.val * A.representative) =
    uniformDeterminantLeviCharacter (BlockDecomposition.ofComposition ν) α (A.columnLevi g) at hc
  rw [← hc, ← hr]
  simp [mul_comm, mul_assoc]

/-- Identifying matching cell groups with the row Levi preserves the
uniform determinant representation. -/
theorem ParameterMatrix.IsMatching.determinant_comp_cell
    {A : ParameterMatrix μ ν} (hA : A.IsMatching) (α : Fˣ →* kˣ) :
    (characterRepresentation
      (uniformDeterminantLeviCharacter (BlockDecomposition.ofComposition ν) α)).comp
        ((A.columnLevi.comp A.cellSection).comp hA.rowGroupEquiv.symm.toMonoidHom) =
      characterRepresentation
        (uniformDeterminantLeviCharacter (BlockDecomposition.ofComposition μ) α) := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro x
  change (uniformDeterminantLeviCharacter (BlockDecomposition.ofComposition ν) α
    (A.columnLevi (A.cellSection (hA.rowGroupEquiv.symm g))) : k) * x = _
  rw [A.uniformDeterminantLeviCharacter_eq, hA.rowLevi_cellSection, MulEquiv.apply_symm_apply]
  rfl

/-- Restricting the ambient determinant representation to a parabolic is
inflation of its product determinant character. -/
theorem determinantRepresentation_parabolic (μ : Composition n) (α : Fˣ →* kˣ) :
    (characterRepresentation (determinantCharacter α n)).comp (parabolic (F := F) μ).subtype =
      (characterRepresentation
        (uniformDeterminantLeviCharacter (BlockDecomposition.ofComposition μ) α)).comp
          (leviProjection μ) := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro x
  have h := DFunLike.congr_fun
    ((BlockDecomposition.ofComposition μ).determinantCharacter_projection α) g
  change determinantCharacter α n g.val =
    uniformDeterminantLeviCharacter (BlockDecomposition.ofComposition μ) α (leviProjection μ g) at h
  change (determinantCharacter α n g.val : k) * x =
    (uniformDeterminantLeviCharacter (BlockDecomposition.ofComposition μ) α
      (leviProjection μ g) : k) * x
  rw [h]

variable [Finite F] {V : Type*} [AddCommGroup V] [Module k V]

/-- A determinant subquotient of induction from unit-size blocks forces
the corresponding determinant subquotient in the actual Levi inducing
representation. This retains the character in nondefining characteristic. -/
theorem determinantLevi_subquotient_of_completeFlagInduction
    (μ : Composition n) (hμ : ∀ i, μ.blocksFun i = 1)
    (τ : Representation k (LeviGroup (F := F) μ) V)
    (hq : (Nat.card F : k) ≠ 0) (α : Fˣ →* kˣ)
    (h : IsSubquotient (characterRepresentation (determinantCharacter α n))
      (parabolicInduction μ τ)) :
    IsSubquotient (characterRepresentation
      (uniformDeterminantLeviCharacter (BlockDecomposition.ofComposition μ) α)) τ := by
  let ν := Composition.ones n
  let p := leviProjection (F := F) ν
  let hp := leviProjection_surjective (F := F) ν
  let δ : Representation k (LeviGroup (F := F) ν) k := characterRepresentation
    (uniformDeterminantLeviCharacter (BlockDecomposition.ofComposition ν) α)
  let : Fintype p.ker := Fintype.ofFinite _
  have hcard : (Fintype.card p.ker : k) ≠ 0 := by
    rw [← Nat.card_eq_fintype_card]
    exact (BlockDecomposition.ofComposition ν).unipotent_card_ne_zero hq
  have hj := (h.comp (parabolic (F := F) ν).subtype).surjectiveJacquet p hp hcard
  rw [determinantRepresentation_parabolic] at hj
  let e := (surjectiveJacquetSplitEquiv p hp (leviSection ν) (leviProjection_section ν)
      (δ.comp p)).trans (splitJacquetInflationEquiv p (leviSection ν)
        (leviProjection_section ν) δ)
  let : AddCommGroup (coindJacquetSpace (parabolic (F := F) μ).subtype
      (parabolic ν) p (τ.comp (leviProjection μ))) := Module.addCommMonoidToAddCommGroup k
  have hδ : IsSubquotient (V := coindJacquetSpace (parabolic (F := F) μ).subtype
      (parabolic ν) p (τ.comp (leviProjection μ))) δ
      (surjectiveJacquet p hp ((parabolicInduction μ τ).comp (parabolic ν).subtype)) := by
    refine (IsSubrepresentation.of_equiv e.symm).isSubquotient.trans ?_
    exact hj
  obtain ⟨q, hq'⟩ := irreducible_subquotient_coindJacquet_orbit
    (parabolic (F := F) μ).subtype (parabolic ν) p hp (τ.comp (leviProjection μ)) δ hδ
  obtain ⟨A, hA⟩ := exists_bruhat_representative μ ν q.out
  have heq : DoubleCoset.mk (parabolic (F := F) μ).subtype.range
      (parabolic ν) A.representative = q := by
    apply Eq.trans ?_ (DoubleCoset.out_eq' q)
    apply DoubleCoset.eq.mpr
    obtain ⟨a, ha, b, hb, he⟩ := DoubleCoset.mem_doubleCoset.mp hA
    exact ⟨a, ⟨⟨a, ha⟩, rfl⟩, b, hb, he⟩
  have hν (j : Fin ν.length) : ν.blocksFun j = 1 := by
    change (List.replicate n 1).get j = 1
    exact List.getElem_replicate j.isLt
  have hm := A.isMatching_of_unit_margins hμ hν
  have hcell : IsSubquotient δ (coindOrbitJacquetProjection
      (parabolic (F := F) μ).subtype (parabolic ν) p hp (τ.comp (leviProjection μ))
      (DoubleCoset.mk (parabolic (F := F) μ).subtype.range
        (parabolic ν) A.representative)).range.toRepresentation := by
    rw [heq]
    exact hq'
  have hrow := hm.subquotient_row_inducing τ δ hcell
  change IsSubquotient ((characterRepresentation
    (uniformDeterminantLeviCharacter (BlockDecomposition.ofComposition ν) α)).comp
      ((A.columnLevi.comp A.cellSection).comp hm.rowGroupEquiv.symm.toMonoidHom)) τ at hrow
  rwa [hm.determinant_comp_cell] at hrow

end FiniteGeneralLinear
