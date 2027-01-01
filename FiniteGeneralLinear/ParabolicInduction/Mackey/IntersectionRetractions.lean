module

public import FiniteGeneralLinear.ParabolicInduction.Mackey.ParabolicIntersections

/-!
# Retractions of a parabolic intersection

Deleting off-diagonal row blocks and deleting off-diagonal column blocks give
commuting retractions of the Mackey intersection. Their composite is the
diagonal-cell projection. This supplies the kernel factorization used in the
proof of the tabular multiplicity formula.

## References

- Carmon2023, Theorems 3.15 and 3.18 (tabular multiplicity and
cuspidal intertwiners);
  Math738Lectures, Chapter 4, sections on parabolic induction and cuspidal representations.
-/

@[expose] public section

namespace FiniteGeneralLinear.ParameterMatrix

variable {F : Type*} [Field F] {n : ℕ} {μ ν : Composition n}

/-- Include the intersection into the row parabolic. -/
def rowInclusion (A : ParameterMatrix μ ν) :
    A.intersection (F := F) →* parabolic (F := F) μ :=
  { toFun := fun g => ⟨g.val, g.property.1⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl }

/-- Conjugate the intersection into the column parabolic. -/
def columnInclusion (A : ParameterMatrix μ ν) :
    A.intersection (F := F) →* parabolic (F := F) ν :=
  { toFun := fun g => ⟨A.representative⁻¹ * g.val * A.representative, by
      have h := g.property.2
      change (MulAut.conj A.representative⁻¹) g.val ∈ parabolic ν at h
      simpa only [MulAut.conj_apply, inv_inv] using h⟩
    map_one' := by apply Subtype.ext; simp
    map_mul' := by
      intro g h
      apply Subtype.ext
      change A.representative⁻¹ * (g * h).val * A.representative =
        (A.representative⁻¹ * g.val * A.representative) *
          (A.representative⁻¹ * h.val * A.representative)
      rw [Subgroup.coe_mul]
      group }

/-- The row Levi homomorphism on the intersection. -/
def rowLevi (A : ParameterMatrix μ ν) : A.intersection (F := F) →* LeviGroup (F := F) μ :=
  (leviProjection μ).comp A.rowInclusion

/-- The column Levi homomorphism on the intersection. -/
def columnLevi (A : ParameterMatrix μ ν) : A.intersection (F := F) →* LeviGroup (F := F) ν :=
  (leviProjection ν).comp A.columnInclusion

/-- Delete all off-diagonal row blocks. -/
def rowRetractionAmbient (A : ParameterMatrix μ ν) :
    A.intersection (F := F) →* GeneralLinear n F :=
  (leviEmbedding μ).comp A.rowLevi

theorem rowRetraction_entry (A : ParameterMatrix μ ν) (g : A.intersection (F := F))
    (c d : A.Cell) :
    (A.rowRetractionAmbient g).val (A.rowEquiv c) (A.rowEquiv d) =
      if c.1 = d.1 then g.val.val (A.rowEquiv c) (A.rowEquiv d) else 0 := by
  change (leviEmbedding μ (leviProjection μ (A.rowInclusion g))).val _ _ = _
  rw [leviEmbedding_projection_apply, A.rowEquiv_index, A.rowEquiv_index]
  rfl

theorem rowRetraction_mem (A : ParameterMatrix μ ν) (g : A.intersection (F := F)) :
    A.rowRetractionAmbient g ∈ A.intersection := by
  apply (A.mem_intersection _).mpr
  intro c d h
  rw [A.rowRetraction_entry, (A.mem_intersection g.val).mp g.property c d h]
  simp

/-- The row retraction is an endomorphism of the intersection. -/
def rowRetraction (A : ParameterMatrix μ ν) :
    A.intersection (F := F) →* A.intersection (F := F) :=
  A.rowRetractionAmbient.codRestrict A.intersection A.rowRetraction_mem

/-- Delete all off-diagonal column blocks, in row cell coordinates. -/
def columnRetractionAmbient (A : ParameterMatrix μ ν) :
    A.intersection (F := F) →* GeneralLinear n F :=
  (MulAut.conj A.representative).toMonoidHom.comp ((leviEmbedding ν).comp A.columnLevi)

theorem columnRetraction_entry (A : ParameterMatrix μ ν) (g : A.intersection (F := F))
    (c d : A.Cell) :
    (A.columnRetractionAmbient g).val (A.rowEquiv c) (A.rowEquiv d) =
      if c.2.1 = d.2.1 then g.val.val (A.rowEquiv c) (A.rowEquiv d) else 0 := by
  change ((A.representative.val * (leviEmbedding ν (leviProjection ν (A.columnInclusion g))).val *
    (A.representative⁻¹).val) : Matrix (Fin n) (Fin n) F)
      (A.rowEquiv c) (A.rowEquiv d) = _
  rw [A.conjugate_entry, leviEmbedding_projection_apply,
    A.columnEquiv_index, A.columnEquiv_index]
  change (if c.2.1 = d.2.1 then
    (A.representative⁻¹ * g.val * A.representative).val
      (A.columnEquiv c) (A.columnEquiv d) else 0) = _
  rw [A.inverse_conjugate_entry]

theorem columnRetraction_mem (A : ParameterMatrix μ ν) (g : A.intersection (F := F)) :
    A.columnRetractionAmbient g ∈ A.intersection := by
  apply (A.mem_intersection _).mpr
  intro c d h
  rw [A.columnRetraction_entry, (A.mem_intersection g.val).mp g.property c d h]
  simp

/-- The column retraction is an endomorphism of the intersection. -/
def columnRetraction (A : ParameterMatrix μ ν) :
    A.intersection (F := F) →* A.intersection (F := F) :=
  A.columnRetractionAmbient.codRestrict A.intersection A.columnRetraction_mem

/-- The cell retraction keeps precisely entries within one common cell. -/
theorem cellRetraction_entry (A : ParameterMatrix μ ν) (g : A.intersection (F := F))
    (c d : A.Cell) :
    (A.cellSection (A.cellProjection g)).val.val (A.rowEquiv c) (A.rowEquiv d) =
      if c.1 = d.1 ∧ c.2.1 = d.2.1 then g.val.val (A.rowEquiv c) (A.rowEquiv d) else 0 := by
  change (A.cellEmbedding (A.cellProjection g)).val _ _ = _
  rw [A.cellEmbedding_apply]
  obtain ⟨i, j, a⟩ := c
  obtain ⟨k, l, b⟩ := d
  dsimp only
  by_cases hik : i = k
  · subst k
    by_cases hjl : j = l
    · subst l
      rw [Matrix.blockDiagonal'_apply_eq, ite_eq_left ⟨rfl, rfl⟩]
      rfl
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (by simpa using hjl)]
      simp [hjl]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (fun h => hik (congrArg Prod.fst h))]
    simp [hik]

/-- The row retraction is idempotent. -/
theorem rowRetraction_idempotent (A : ParameterMatrix μ ν) (g : A.intersection (F := F)) :
    A.rowRetraction (A.rowRetraction g) = A.rowRetraction g := by
  apply Subtype.ext
  apply Units.ext
  ext x y
  obtain ⟨c, rfl⟩ := A.rowEquiv.surjective x
  obtain ⟨d, rfl⟩ := A.rowEquiv.surjective y
  change (A.rowRetractionAmbient (A.rowRetraction g)).val _ _ = _
  rw [A.rowRetraction_entry]
  change (if c.1 = d.1 then (A.rowRetractionAmbient g).val _ _ else 0) =
    (A.rowRetractionAmbient g).val (A.rowEquiv c) (A.rowEquiv d)
  simp only [A.rowRetraction_entry]
  split_ifs <;> rfl

/-- Applying both retractions extracts the diagonal cells. -/
theorem row_column_retraction (A : ParameterMatrix μ ν) (g : A.intersection (F := F)) :
    A.rowRetraction (A.columnRetraction g) = A.cellSection (A.cellProjection g) := by
  apply Subtype.ext
  apply Units.ext
  ext x y
  obtain ⟨c, rfl⟩ := A.rowEquiv.surjective x
  obtain ⟨d, rfl⟩ := A.rowEquiv.surjective y
  change (A.rowRetractionAmbient (A.columnRetraction g)).val _ _ = _
  rw [A.rowRetraction_entry, A.cellRetraction_entry]
  change (if c.1 = d.1 then (A.columnRetractionAmbient g).val _ _ else 0) = _
  rw [A.columnRetraction_entry]
  split_ifs <;> simp_all

/-- Applying the retractions in the other order gives the same diagonal cells. -/
theorem column_row_retraction (A : ParameterMatrix μ ν) (g : A.intersection (F := F)) :
    A.columnRetraction (A.rowRetraction g) = A.cellSection (A.cellProjection g) := by
  apply Subtype.ext
  apply Units.ext
  ext x y
  obtain ⟨c, rfl⟩ := A.rowEquiv.surjective x
  obtain ⟨d, rfl⟩ := A.rowEquiv.surjective y
  change (A.columnRetractionAmbient (A.rowRetraction g)).val _ _ = _
  rw [A.columnRetraction_entry, A.cellRetraction_entry]
  change (if c.2.1 = d.2.1 then (A.rowRetractionAmbient g).val _ _ else 0) = _
  rw [A.rowRetraction_entry]
  split_ifs <;> simp_all

@[simp]
theorem rowLevi_rowRetraction (A : ParameterMatrix μ ν) (g : A.intersection (F := F)) :
    A.rowLevi (A.rowRetraction g) = A.rowLevi g :=
  leviProjection_section μ (A.rowLevi g)

@[simp]
theorem columnLevi_columnRetraction (A : ParameterMatrix μ ν)
    (g : A.intersection (F := F)) :
    A.columnLevi (A.columnRetraction g) = A.columnLevi g := by
  have he : A.columnInclusion (A.columnRetraction g) = leviSection ν (A.columnLevi g) := by
    apply Subtype.ext
    change A.representative⁻¹ *
      (A.representative * leviEmbedding ν (A.columnLevi g) * A.representative⁻¹) *
        A.representative = leviEmbedding ν (A.columnLevi g)
    group
  change leviProjection ν (A.columnInclusion (A.columnRetraction g)) = _
  rw [he, leviProjection_section]

/-- Every element in the cell kernel factors through the two kernels invisible
to the respective inflated representations.
-/
theorem cellKernel_factorization (A : ParameterMatrix μ ν)
    (u : (A.cellProjection (F := F)).ker) :
    ∃ a b : A.intersection, u.val = a * b ∧ A.columnLevi a = 1 ∧ A.rowLevi b = 1 := by
  refine ⟨A.rowRetraction u.val, (A.rowRetraction u.val)⁻¹ * u.val, ?_, ?_, ?_⟩
  · simp
  · have he : A.columnRetraction (A.rowRetraction u.val) = 1 := by
      rw [A.column_row_retraction, u.property, map_one]
    have hf := congrArg A.columnLevi he
    simpa only [A.columnLevi_columnRetraction, map_one] using hf
  · simp only [map_mul, map_inv, A.rowLevi_rowRetraction, inv_mul_cancel]

end FiniteGeneralLinear.ParameterMatrix
