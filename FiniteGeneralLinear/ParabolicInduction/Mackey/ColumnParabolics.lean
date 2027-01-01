module

public import FiniteGeneralLinear.ParabolicInduction.Mackey.RowParabolics

/-! # The column parabolics of a parameter matrix

## References

- Carmon2023, Theorems 3.15 and 3.18 (tabular multiplicity and
cuspidal intertwiners);
  Math738Lectures, Chapter 4, sections on parabolic induction and cuspidal representations.
-/

@[expose] public section

namespace FiniteGeneralLinear.ParameterMatrix

variable {F : Type*} [Field F] {n : ℕ} {μ ν : Composition n}

/-- The column composition, allowing zero-sized cells. -/
abbrev columnDecomposition (A : ParameterMatrix μ ν) (j : Fin ν.length) :
    BlockDecomposition (ν.blocksFun j) := A.transpose.rowDecomposition j

/-- Exchange row-first and column-first indexing of the cell Levi. -/
def cellSwap (A : ParameterMatrix μ ν) :
    (∀ i j, GeneralLinear (A i j) F) ≃* (∀ j i, GeneralLinear (A i j) F) :=
  piCommGroup _

theorem column_coordinates (A : ParameterMatrix μ ν) (j : Fin ν.length)
    (c : Σ i, Fin (A i j)) :
    ν.embedding j ((A.columnDecomposition j).coordinates c) =
      A.columnEquiv ⟨c.1, j, c.2⟩ := rfl

/-- A diagonal column block lies in the corresponding column parabolic. -/
theorem columnLevi_mem (A : ParameterMatrix μ ν) (g : A.intersection (F := F)) (j) :
    A.columnLevi g j ∈ (A.columnDecomposition j).parabolic := by
  intro x y hxy
  obtain ⟨⟨i, a⟩, rfl⟩ := (A.columnDecomposition j).coordinates.surjective x
  obtain ⟨⟨k, b⟩, rfl⟩ := (A.columnDecomposition j).coordinates.surjective y
  erw [BlockDecomposition.index_coordinates, BlockDecomposition.index_coordinates] at hxy
  change (A.representative⁻¹ * g.val * A.representative).val
    (A.columnEquiv ⟨i, j, a⟩) (A.columnEquiv ⟨k, j, b⟩) = 0
  rw [A.inverse_conjugate_entry]
  exact (A.mem_intersection g.val).mp g.property _ _ (Or.inl hxy)

/-- The column quotient of the intersection. -/
def columnQuotient (A : ParameterMatrix μ ν) :
    A.intersection (F := F) →* (∀ j, (A.columnDecomposition j).parabolic (F := F)) where
  toFun g j := ⟨A.columnLevi g j, A.columnLevi_mem g j⟩
  map_one' := by funext j; apply Subtype.ext; exact congrFun A.columnLevi.map_one j
  map_mul' g h := by funext j; apply Subtype.ext; exact congrFun (A.columnLevi.map_mul g h) j

theorem columnProduct_embedding_mem (A : ParameterMatrix μ ν)
    (p : ∀ j, (A.columnDecomposition j).parabolic (F := F)) :
    A.representative * leviEmbedding ν (fun j => (p j).val) * A.representative⁻¹ ∈
      A.intersection := by
  apply (A.mem_intersection _).mpr
  rintro ⟨i, j, a⟩ ⟨k, l, b⟩ h
  change ((A.representative.val * (leviEmbedding ν (fun j => (p j).val)).val *
    (A.representative⁻¹).val) : Matrix (Fin n) (Fin n) F)
      (A.rowEquiv ⟨i, j, a⟩) (A.rowEquiv ⟨k, l, b⟩) = 0
  rw [A.conjugate_entry]
  change (leviEmbedding ν (fun j => (p j).val)).val
    (ν.blocksFinEquiv ⟨j, (A.columnDecomposition j).coordinates ⟨i, a⟩⟩)
    (ν.blocksFinEquiv ⟨l, (A.columnDecomposition l).coordinates ⟨k, b⟩⟩) = 0
  rw [leviEmbedding_apply_cell]
  by_cases hjl : j = l
  · subst l
    rw [Matrix.blockDiagonal'_apply_eq]
    apply (p j).property
    erw [BlockDecomposition.index_coordinates, BlockDecomposition.index_coordinates]
    exact h.resolve_right (lt_irrefl j)
  · exact Matrix.blockDiagonal'_apply_ne _ _ _ hjl

/-- The diagonal product of column parabolics, conjugated into the intersection. -/
def columnProductSection (A : ParameterMatrix μ ν) :
    (∀ j, (A.columnDecomposition j).parabolic (F := F)) →* A.intersection (F := F) :=
  ((MulAut.conj A.representative).toMonoidHom.comp
    ((leviEmbedding ν).comp (MonoidHom.piMap fun j =>
      (A.columnDecomposition j).parabolic.subtype))).codRestrict A.intersection
        A.columnProduct_embedding_mem

@[simp]
theorem columnQuotient_section (A : ParameterMatrix μ ν)
    (p : ∀ j, (A.columnDecomposition j).parabolic (F := F)) :
    A.columnQuotient (A.columnProductSection p) = p := by
  have hinc : A.columnInclusion (A.columnProductSection p) =
      leviSection ν (fun j => (p j).val) := by
    apply Subtype.ext
    change A.representative⁻¹ *
      (A.representative * leviEmbedding ν (fun j => (p j).val) * A.representative⁻¹) *
        A.representative = leviEmbedding ν (fun j => (p j).val)
    group
  funext j
  apply Subtype.ext
  change leviProjection ν (A.columnInclusion (A.columnProductSection p)) j = (p j).val
  rw [hinc, leviProjection_section]

theorem columnQuotient_surjective (A : ParameterMatrix μ ν) :
    Function.Surjective (A.columnQuotient (F := F)) :=
  fun p => ⟨A.columnProductSection p, A.columnQuotient_section p⟩

/-- The column quotient preserves the cell projection after exchanging indices. -/
theorem columnQuotient_projection (A : ParameterMatrix μ ν) (g : A.intersection (F := F)) :
    A.cellSwap.symm (MonoidHom.piMap (fun j => (A.columnDecomposition j).projection)
      (A.columnQuotient g)) = A.cellProjection g := by
  funext i j
  apply Units.ext
  ext a b
  change (A.representative⁻¹ * g.val * A.representative).val
    (A.columnEquiv ⟨i, j, a⟩) (A.columnEquiv ⟨i, j, b⟩) =
      g.val.val (A.rowEquiv ⟨i, j, a⟩) (A.rowEquiv ⟨i, j, b⟩)
  exact A.inverse_conjugate_entry _ _ _

/-- The column quotient preserves the diagonal-cell section after exchanging indices. -/
theorem columnQuotient_cellSection (A : ParameterMatrix μ ν)
    (d : ∀ i j, GeneralLinear (A i j) F) :
    A.columnQuotient (A.cellSection d) =
      MonoidHom.piMap (fun j => (A.columnDecomposition j).sectionHom) (A.cellSwap d) := by
  funext j
  apply Subtype.ext
  apply Units.ext
  ext x y
  obtain ⟨⟨i, a⟩, rfl⟩ := (A.columnDecomposition j).coordinates.surjective x
  obtain ⟨⟨k, b⟩, rfl⟩ := (A.columnDecomposition j).coordinates.surjective y
  change (A.representative⁻¹ * A.cellEmbedding d * A.representative).val
    (A.columnEquiv ⟨i, j, a⟩) (A.columnEquiv ⟨k, j, b⟩) =
      ((A.columnDecomposition j).embedding (fun i => d i j)).val
        ((A.columnDecomposition j).coordinates ⟨i, a⟩)
        ((A.columnDecomposition j).coordinates ⟨k, b⟩)
  erw [A.inverse_conjugate_entry, A.cellEmbedding_apply, BlockDecomposition.embedding_apply]
  by_cases hik : i = k
  · subst k
    rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (by simpa using hik),
      Matrix.blockDiagonal'_apply_ne _ _ _ hik]

variable {k : Type*} [Field k] [CharZero k] [Finite F]
  {V : Fin ν.length → Type*} [∀ j, AddCommGroup (V j)]
  [∀ j, Module k (V j)] [∀ j, Module.Finite k (V j)]

/-- The column Jacquet module factors over the column groups, with the cell
indices exchanged to keep the original row-first Levi coordinates. -/
noncomputable def columnJacquetTensorEquiv (A : ParameterMatrix μ ν)
    (π : ∀ j, Representation k (GeneralLinear (ν.blocksFun j) F) (V j)) :
    Representation.Equiv (A.columnCellJacquet (externalTensorFamily π))
      ((externalTensorFamily (fun j => (A.columnDecomposition j).jacquet (π j))).comp
        A.cellSwap.toMonoidHom) :=
  (splitJacquetQuotientEquiv A.columnQuotient A.columnQuotient_surjective
    (A.cellSwap.symm.toMonoidHom.comp
      (MonoidHom.piMap fun j => (A.columnDecomposition j).projection)) A.cellProjection
    A.columnQuotient_projection
    ((MonoidHom.piMap fun j => (A.columnDecomposition j).sectionHom).comp A.cellSwap.toMonoidHom)
    A.cellSection A.columnQuotient_cellSection
    (externalTensorFamily fun j => (π j).comp (A.columnDecomposition j).parabolic.subtype)).trans
      ((splitJacquetRelabelEquiv (MonoidHom.piMap fun j => (A.columnDecomposition j).projection)
        (MonoidHom.piMap fun j => (A.columnDecomposition j).sectionHom) A.cellSwap
        (externalTensorFamily fun j =>
          (π j).comp (A.columnDecomposition j).parabolic.subtype)).trans
          (representationCompEquiv A.cellSwap.toMonoidHom
            (splitJacquetTensorFamilyEquiv (fun j => (A.columnDecomposition j).projection)
              (fun j => (A.columnDecomposition j).sectionHom)
              (fun j => (π j).comp (A.columnDecomposition j).parabolic.subtype))))

open scoped BigOperators in
/-- The column contribution to the tabular formula is the product of the
individual column induction multiplicities.
-/
theorem column_cell_multiplicity [IsAlgClosed k] (A : ParameterMatrix μ ν)
    (π : ∀ j, Representation k (GeneralLinear (ν.blocksFun j) F) (V j))
    (χ : ∀ i j, IrreducibleCharacter k (GeneralLinear (A i j) F)) :
    multiplicity (IrreducibleCharacter.tensorMatrixEquiv χ)
        (A.columnCellJacquet (externalTensorFamily π)) =
      ∏ j, Module.finrank k ((π j).IntertwiningMap
        ((A.columnDecomposition j).induction
          (externalTensorFamily (fun i => (χ i j).representation)))) := by
  classical
  let σ := externalTensorFamily (fun j => externalTensorFamily (fun i => (χ i j).representation))
  let τ : Representation k (∀ j i, GeneralLinear (A i j) F)
      (PiTensorProduct k (fun j => Representation.invariants
        (((π j).comp (A.columnDecomposition j).parabolic.subtype).comp
          (A.columnDecomposition j).projection.ker.subtype))) :=
    externalTensorFamily (fun j => (A.columnDecomposition j).jacquet (π j))
  have hsrc : (IrreducibleCharacter.tensorMatrixEquiv χ).representation.character =
      Representation.character (σ.comp A.cellSwap.toMonoidHom) := by
    funext g
    rw [IrreducibleCharacter.representation_character,
      IrreducibleCharacter.tensorMatrixEquiv_val]
    change (∏ i, ∏ j, (χ i j).val (g i j)) = σ.character (A.cellSwap g)
    simp only [σ, externalTensorFamily_character, IrreducibleCharacter.representation_character]
    exact Finset.prod_comm
  have htgt := Representation.char_iso (A.columnJacquetTensorEquiv π)
  unfold multiplicity
  rw [finrank_intertwining_character_congr_right _ _ _ htgt,
    finrank_intertwining_character_congr_left _ _ _ hsrc]
  change Module.finrank k (Representation.IntertwiningMap
    (σ.comp A.cellSwap.toMonoidHom) (τ.comp A.cellSwap.toMonoidHom)) = _
  rw [← (intertwiningGroupEquiv A.cellSwap σ τ).finrank_eq]
  change Module.finrank k ((externalTensorFamily _).IntertwiningMap (externalTensorFamily _)) = _
  erw [finrank_externalTensorFamily_intertwining]
  apply Finset.prod_congr rfl
  intro j _
  erw [finrank_intertwining_comm]
  exact ((A.columnDecomposition j).adjunction (π j) _).finrank_eq.symm

end FiniteGeneralLinear.ParameterMatrix
