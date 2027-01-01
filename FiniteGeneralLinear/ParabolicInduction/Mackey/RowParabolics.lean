module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.BlockDecomposition
public import FiniteGeneralLinear.ParabolicInduction.Mackey.IntersectionRetractions
public import FiniteGeneralLinear.ParabolicInduction.Mackey.MackeyJacquet
public import FiniteGeneralLinear.FiniteGroup.Jacquet.JacquetQuotients
public import FiniteGeneralLinear.FiniteGroup.Jacquet.JacquetCharacters

/-!
# The row parabolics of a parameter matrix

Projection onto diagonal row blocks identifies a quotient of the Mackey
intersection with the product of the row parabolics. This makes the row
Jacquet factorization in Theorem 3.15 a consequence of the general tensor and
quotient results.

## References

- Carmon2023, Theorems 3.15 and 3.18 (tabular multiplicity and
cuspidal intertwiners);
  Math738Lectures, Chapter 4, sections on parabolic induction and cuspidal representations.
-/

@[expose] public section

namespace FiniteGeneralLinear.ParameterMatrix

variable {F : Type*} [Field F] {n : ℕ} {μ ν : Composition n}

/-- The row composition, allowing zero-sized cells. -/
abbrev rowDecomposition (A : ParameterMatrix μ ν) (i : Fin μ.length) :
    BlockDecomposition (μ.blocksFun i) where
  length := ν.length
  size := A i
  coordinates := finSigmaFinEquiv.trans (finCongr (A.row_sum i))

theorem row_coordinates (A : ParameterMatrix μ ν) (i : Fin μ.length)
    (c : Σ j, Fin (A i j)) :
    μ.embedding i ((A.rowDecomposition i).coordinates c) = A.rowEquiv ⟨i, c⟩ := rfl

/-- A diagonal row block of the intersection lies in the corresponding row parabolic. -/
theorem rowLevi_mem (A : ParameterMatrix μ ν) (g : A.intersection (F := F)) (i) :
    A.rowLevi g i ∈ (A.rowDecomposition i).parabolic := by
  intro x y hxy
  obtain ⟨⟨j, a⟩, rfl⟩ := (A.rowDecomposition i).coordinates.surjective x
  obtain ⟨⟨l, b⟩, rfl⟩ := (A.rowDecomposition i).coordinates.surjective y
  erw [BlockDecomposition.index_coordinates, BlockDecomposition.index_coordinates] at hxy
  exact (A.mem_intersection g.val).mp g.property ⟨i, j, a⟩ ⟨i, l, b⟩ (Or.inr hxy)

/-- The row quotient of the intersection. -/
def rowQuotient (A : ParameterMatrix μ ν) :
    A.intersection (F := F) →* (∀ i, (A.rowDecomposition i).parabolic (F := F)) where
  toFun g i := ⟨A.rowLevi g i, A.rowLevi_mem g i⟩
  map_one' := by funext i; apply Subtype.ext; exact congrFun A.rowLevi.map_one i
  map_mul' g h := by funext i; apply Subtype.ext; exact congrFun (A.rowLevi.map_mul g h) i

theorem rowProduct_embedding_mem (A : ParameterMatrix μ ν)
    (p : ∀ i, (A.rowDecomposition i).parabolic (F := F)) :
    leviEmbedding μ (fun i => (p i).val) ∈ A.intersection := by
  apply (A.mem_intersection _).mpr
  rintro ⟨i, j, a⟩ ⟨k, l, b⟩ h
  change (leviEmbedding μ (fun i => (p i).val)).val
    (μ.blocksFinEquiv ⟨i, (A.rowDecomposition i).coordinates ⟨j, a⟩⟩)
    (μ.blocksFinEquiv ⟨k, (A.rowDecomposition k).coordinates ⟨l, b⟩⟩) = 0
  rw [leviEmbedding_apply_cell]
  by_cases hik : i = k
  · subst k
    rw [Matrix.blockDiagonal'_apply_eq]
    apply (p i).property
    erw [BlockDecomposition.index_coordinates, BlockDecomposition.index_coordinates]
    exact h.resolve_left (lt_irrefl i)
  · exact Matrix.blockDiagonal'_apply_ne _ _ _ hik

/-- Embed the product of row parabolics as row-block diagonal matrices. -/
def rowProductSection (A : ParameterMatrix μ ν) :
    (∀ i, (A.rowDecomposition i).parabolic (F := F)) →* A.intersection (F := F) :=
  ((leviEmbedding μ).comp (MonoidHom.piMap fun i =>
    (A.rowDecomposition i).parabolic.subtype)).codRestrict A.intersection
      A.rowProduct_embedding_mem

@[simp]
theorem rowQuotient_section (A : ParameterMatrix μ ν)
    (p : ∀ i, (A.rowDecomposition i).parabolic (F := F)) :
    A.rowQuotient (A.rowProductSection p) = p := by
  funext i
  apply Subtype.ext
  exact congrFun (leviProjection_section μ (fun i => (p i).val)) i

theorem rowQuotient_surjective (A : ParameterMatrix μ ν) :
    Function.Surjective (A.rowQuotient (F := F)) :=
  fun p => ⟨A.rowProductSection p, A.rowQuotient_section p⟩

/-- The row quotient preserves the common cell projection. -/
theorem rowQuotient_projection (A : ParameterMatrix μ ν) (g : A.intersection (F := F)) :
    MonoidHom.piMap (fun i => (A.rowDecomposition i).projection) (A.rowQuotient g) =
      A.cellProjection g := by
  funext i j
  apply Units.ext
  ext a b
  rfl

/-- The row quotient preserves the diagonal-cell section. -/
theorem rowQuotient_cellSection (A : ParameterMatrix μ ν)
    (d : ∀ i j, GeneralLinear (A i j) F) :
    A.rowQuotient (A.cellSection d) =
      MonoidHom.piMap (fun i => (A.rowDecomposition i).sectionHom) d := by
  funext i
  apply Subtype.ext
  apply Units.ext
  ext x y
  obtain ⟨⟨j, a⟩, rfl⟩ := (A.rowDecomposition i).coordinates.surjective x
  obtain ⟨⟨l, b⟩, rfl⟩ := (A.rowDecomposition i).coordinates.surjective y
  change (A.cellEmbedding d).val (A.rowEquiv ⟨i, j, a⟩) (A.rowEquiv ⟨i, l, b⟩) =
    ((A.rowDecomposition i).embedding (d i)).val
      ((A.rowDecomposition i).coordinates ⟨j, a⟩)
      ((A.rowDecomposition i).coordinates ⟨l, b⟩)
  rw [A.cellEmbedding_apply, BlockDecomposition.embedding_apply]
  by_cases hjl : j = l
  · subst l
    rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (by simpa using hjl),
      Matrix.blockDiagonal'_apply_ne _ _ _ hjl]

variable {k : Type*} [Field k] [CharZero k] [Finite F]
  {V : Fin μ.length → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module k (V i)] [∀ i, Module.Finite k (V i)]

/-- The row Jacquet module is the external tensor product of the individual row
Jacquet modules. The quotient and tensor equivalences supply the actual map. -/
noncomputable def rowJacquetTensorEquiv (A : ParameterMatrix μ ν)
    (π : ∀ i, Representation k (GeneralLinear (μ.blocksFun i) F) (V i)) :
    Representation.Equiv (A.rowCellJacquet (externalTensorFamily π))
      (externalTensorFamily (fun i => (A.rowDecomposition i).jacquet (π i))) :=
  (splitJacquetQuotientEquiv A.rowQuotient A.rowQuotient_surjective
    (MonoidHom.piMap fun i => (A.rowDecomposition i).projection) A.cellProjection
    A.rowQuotient_projection (MonoidHom.piMap fun i => (A.rowDecomposition i).sectionHom)
    A.cellSection A.rowQuotient_cellSection
    (externalTensorFamily fun i => (π i).comp (A.rowDecomposition i).parabolic.subtype)).trans
      (splitJacquetTensorFamilyEquiv (fun i => (A.rowDecomposition i).projection)
        (fun i => (A.rowDecomposition i).sectionHom)
        (fun i => (π i).comp (A.rowDecomposition i).parabolic.subtype))

open scoped BigOperators in
/-- The row contribution to the tabular formula is a product of parabolic
induction multiplicities inside the individual row groups.
-/
theorem row_cell_multiplicity [IsAlgClosed k] (A : ParameterMatrix μ ν)
    (π : ∀ i, Representation k (GeneralLinear (μ.blocksFun i) F) (V i))
    (χ : ∀ i j, IrreducibleCharacter k (GeneralLinear (A i j) F)) :
    multiplicity (IrreducibleCharacter.tensorMatrixEquiv χ)
        (A.rowCellJacquet (externalTensorFamily π)) =
      ∏ i, Module.finrank k ((π i).IntertwiningMap
        ((A.rowDecomposition i).induction
          (externalTensorFamily (fun j => (χ i j).representation)))) := by
  classical
  have h := finrank_intertwining_character_congr_right
    (IrreducibleCharacter.tensorMatrixEquiv χ).representation _ _
    (Representation.char_iso (A.rowJacquetTensorEquiv π))
  change multiplicity (IrreducibleCharacter.tensorMatrixEquiv χ) _ =
    multiplicity (IrreducibleCharacter.tensorFamily
      (fun i => IrreducibleCharacter.tensorFamily (χ i)))
      (externalTensorFamily (fun i => (A.rowDecomposition i).jacquet (π i))) at h
  rw [h, multiplicity_tensorFamily]
  apply Finset.prod_congr rfl
  intro i _
  have hc : (IrreducibleCharacter.tensorFamily (χ i)).representation.character =
      (externalTensorFamily (fun j => (χ i j).representation)).character := by
    funext g
    simp only [IrreducibleCharacter.representation_character,
      IrreducibleCharacter.tensorFamily_val, externalTensorFamily_character]
  unfold multiplicity
  rw [finrank_intertwining_comm]
  exact (finrank_intertwining_character_congr_right _ _ _ hc).trans
    ((A.rowDecomposition i).adjunction (π i) _).finrank_eq.symm

end FiniteGeneralLinear.ParameterMatrix
