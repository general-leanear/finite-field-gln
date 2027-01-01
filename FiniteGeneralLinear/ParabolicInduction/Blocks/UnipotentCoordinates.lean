module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.BlockDecomposition

/-!
# Coordinates on the unipotent radical

The entries strictly above the diagonal blocks are independent affine
coordinates on the kernel of the Levi projection.

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.BlockDecomposition

variable {F : Type*} [Field F] {n : ℕ} (D : BlockDecomposition n)

/-- Matrix positions strictly above the diagonal blocks. -/
abbrev UpperPositions := {p : Fin n × Fin n // D.index p.1 < D.index p.2}

/-- Fill the strictly upper blocks with independent coordinates. -/
def upperMatrix (f : D.UpperPositions → F) : Matrix (Fin n) (Fin n) F :=
  fun x y => if h : D.index x < D.index y then f ⟨(x, y), h⟩ else 0

@[simp]
theorem upperMatrix_of_lt (f : D.UpperPositions → F) (x y : Fin n)
    (h : D.index x < D.index y) : D.upperMatrix f x y = f ⟨(x, y), h⟩ := by
  simp [upperMatrix, h]

@[simp]
theorem upperMatrix_of_not_lt (f : D.UpperPositions → F) (x y : Fin n)
    (h : ¬ D.index x < D.index y) : D.upperMatrix f x y = 0 := by
  simp [upperMatrix, h]

theorem upperMatrix_add (f g : D.UpperPositions → F) :
    D.upperMatrix (f + g) = D.upperMatrix f + D.upperMatrix g := by
  ext x y
  by_cases h : D.index x < D.index y <;> simp [upperMatrix, h]

@[simp]
theorem upperMatrix_zero : D.upperMatrix (0 : D.UpperPositions → F) = 0 := by
  ext x y
  simp [upperMatrix]

theorem upperMatrix_single (p : D.UpperPositions) (t : F) :
    D.upperMatrix (Pi.single p t) = Matrix.single p.val.1 p.val.2 t := by
  classical
  rcases p with ⟨⟨i, j⟩, hp⟩
  ext x y
  by_cases h : D.index x < D.index y
  · simp [upperMatrix, h, Pi.single_apply, Matrix.single_apply, Subtype.ext_iff,
      Prod.mk.injEq, eq_comm]
  · have hne : ¬ (x = i ∧ y = j) := by
      rintro ⟨rfl, rfl⟩
      exact h hp
    simp only [upperMatrix, dite_eq_right h, Matrix.single_apply]
    split_ifs with hij
    · exact (hne ⟨hij.1.symm, hij.2.symm⟩).elim
    · rfl

theorem unitriangular_matrix_triangular (f : D.UpperPositions → F) :
    (1 + D.upperMatrix f).BlockTriangular D.index := by
  intro x y h
  have hxy : x ≠ y := by rintro rfl; exact (lt_irrefl _ h)
  simp [upperMatrix, not_lt_of_gt h, hxy]

/-- The diagonal blocks of the affine unipotent matrix are identity matrices. -/
theorem unitriangular_matrix_block (f : D.UpperPositions → F) (i) :
    D.block (1 + D.upperMatrix f) i = 1 := by
  ext x y
  simp [block, upperMatrix, Matrix.one_apply, D.coordinates.injective.eq_iff]

theorem unitriangular_matrix_det (f : D.UpperPositions → F) :
    (1 + D.upperMatrix f).det = 1 := by
  rw [(D.unitriangular_matrix_triangular f).det]
  apply Finset.prod_eq_one
  intro i _
  have he : (1 + D.upperMatrix f).toSquareBlock D.index i = 1 := by
    ext x y
    have hxy : D.index x.val = D.index y.val := x.property.trans y.property.symm
    simp [Matrix.toSquareBlock_def, upperMatrix, hxy,
      Matrix.one_apply, Subtype.ext_iff]
  rw [he, Matrix.det_one]

/-- The unit represented by the affine coordinates. -/
def upperUnit (f : D.UpperPositions → F) : GeneralLinear n F :=
  ((Matrix.isUnit_iff_isUnit_det (1 + D.upperMatrix f)).mpr
    (by rw [D.unitriangular_matrix_det]; exact isUnit_one)).unit

@[simp]
theorem upperUnit_val (f : D.UpperPositions → F) :
    (D.upperUnit f).val = 1 + D.upperMatrix f := IsUnit.unit_spec _

/-- The affine coordinates as an element of the unipotent kernel. -/
def upperKernel (f : D.UpperPositions → F) : (D.projection (F := F)).ker :=
  ⟨⟨D.upperUnit f, by
      change (D.upperUnit f).val.BlockTriangular D.index
      rw [upperUnit_val]
      exact D.unitriangular_matrix_triangular f⟩, by
    change D.projection _ = 1
    funext i
    apply Units.ext
    change D.block (D.upperUnit f).val i = 1
    rw [upperUnit_val, unitriangular_matrix_block]⟩

/-- Diagonal-block entries of a unipotent element are those of the identity. -/
theorem kernel_entry_same_block (u : (D.projection (F := F)).ker) (x y : Fin n)
    (hxy : D.index x = D.index y) :
    u.val.val.val x y = (1 : Matrix (Fin n) (Fin n) F) x y := by
  obtain ⟨⟨i, a⟩, rfl⟩ := D.coordinates.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := D.coordinates.surjective y
  simp only [index_coordinates] at hxy
  subst j
  have he := congrArg (fun d : D.Levi (F := F) => (d i).val a b) u.property
  change D.block u.val.val.val i a b = (1 : Matrix (Fin (D.size i)) (Fin (D.size i)) F) a b at he
  simpa only [block, Matrix.submatrix_apply, Matrix.one_apply,
    D.coordinates.injective.eq_iff, Sigma.mk.inj_iff, heq_eq_eq, true_and] using he

/-- Independent strictly upper block entries parameterize the whole kernel. -/
def upperKernelEquiv : (D.UpperPositions → F) ≃ (D.projection (F := F)).ker where
  toFun := D.upperKernel
  invFun u p := u.val.val.val p.val.1 p.val.2
  left_inv f := by
    funext p
    change (D.upperUnit f).val p.val.1 p.val.2 = f p
    rw [upperUnit_val]
    have hp : p.val.1 ≠ p.val.2 := by intro h; exact (ne_of_lt p.property) (congrArg D.index h)
    simp [upperMatrix, p.property, hp]
  right_inv u := by
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    ext x y
    change (D.upperUnit _).val x y = u.val.val.val x y
    rw [upperUnit_val]
    rcases lt_trichotomy (D.index x) (D.index y) with h | h | h
    · have hxy : x ≠ y := by intro he; exact (ne_of_lt h) (congrArg D.index he)
      simp [upperMatrix, h, hxy]
    · rw [Matrix.add_apply, upperMatrix_of_not_lt _ _ _ _ (by omega), add_zero]
      exact (D.kernel_entry_same_block u x y h).symm
    · have hxy : x ≠ y := by intro he; exact (ne_of_gt h) (congrArg D.index he)
      have hu := u.val.property h
      simp [upperMatrix, not_lt_of_gt h, hxy, hu]

/-- The trace of a matrix is the sum of its diagonal-block traces. -/
theorem trace_eq_sum_blocks (X : Matrix (Fin n) (Fin n) F) :
    Matrix.trace X = ∑ i, Matrix.trace (D.block X i) := by
  change (∑ x : Fin n, X x x) = _
  rw [← Equiv.sum_comp D.coordinates, Fintype.sum_sigma]
  rfl

end FiniteGeneralLinear.BlockDecomposition
