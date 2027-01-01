module

public import FiniteGeneralLinear.Core.LeviDecomposition
public import FiniteGeneralLinear.FiniteGroup.Jacquet.JacquetAdjunction
public import FiniteGeneralLinear.FiniteGroup.Induction.Induction

/-!
# Parabolics with zero-sized blocks

The rows and columns of a parameter matrix may contain zero entries. An ordered
block decomposition records its coordinate equivalence explicitly and allows
empty blocks. Its triangular group, diagonal quotient, and section extend the
constructions for compositions to this setting.

## References

- Carmon2023, Theorems 3.15 and 3.18 (tabular multiplicity and
cuspidal intertwiners);
  Math738Lectures, Chapter 4, sections on parabolic induction and cuspidal representations.
-/

@[expose] public section

namespace FiniteGeneralLinear

/-- Ordered blocks, including empty blocks, in a specified coordinate system. -/
structure BlockDecomposition (n : ℕ) where
  /-- The number of blocks, including blocks of size zero. -/
  length : ℕ
  /-- The dimension assigned to each block. -/
  size : Fin length → ℕ
  /-- Identify the disjoint union of block coordinates with the ambient coordinates. -/
  coordinates : (Σ i, Fin (size i)) ≃ Fin n

namespace BlockDecomposition

variable {n : ℕ}

/-- A positive composition gives its usual ordered block decomposition. -/
abbrev ofComposition (μ : Composition n) : BlockDecomposition n :=
  ⟨μ.length, μ.blocksFun, μ.blocksFinEquiv⟩

/-- The block index of a coordinate. -/
def index (D : BlockDecomposition n) (x : Fin n) : Fin D.length := (D.coordinates.symm x).1

@[simp]
theorem index_coordinates (D : BlockDecomposition n) (i) (a : Fin (D.size i)) :
    D.index (D.coordinates ⟨i, a⟩) = i := by simp [index]

variable {F : Type*} [Field F]

/-- The upper triangular subgroup for the ordered blocks. -/
def parabolic (D : BlockDecomposition n) : Subgroup (GeneralLinear n F) :=
  blockTriangularSubgroup D.index

/-- The product of the diagonal block groups. -/
abbrev Levi (D : BlockDecomposition n) := ∀ i, GeneralLinear (D.size i) F

/-- Extract a diagonal block. -/
def block (D : BlockDecomposition n) (g : Matrix (Fin n) (Fin n) F) (i : Fin D.length) :
    Matrix (Fin (D.size i)) (Fin (D.size i)) F :=
  g.submatrix (fun a => D.coordinates ⟨i, a⟩) (fun b => D.coordinates ⟨i, b⟩)

@[simp]
theorem block_one (D : BlockDecomposition n) (i) :
    D.block (1 : Matrix (Fin n) (Fin n) F) i = 1 := by
  ext a b
  simp [block, Matrix.one_apply, D.coordinates.injective.eq_iff]

/-- Diagonal blocks multiply independently, also in the presence of empty blocks. -/
theorem block_mul (D : BlockDecomposition n) (g h : D.parabolic (F := F)) (i) :
    D.block (g.val * h.val).val i = D.block g.val.val i * D.block h.val.val i := by
  ext a b
  change (∑ x : Fin n, g.val.val (D.coordinates ⟨i, a⟩) x *
    h.val.val x (D.coordinates ⟨i, b⟩)) = _
  rw [← Equiv.sum_comp D.coordinates]
  simp only [Fintype.sum_sigma]
  apply Finset.sum_eq_single i
  · intro j _ hji
    apply Finset.sum_eq_zero
    intro c _
    rcases lt_or_gt_of_ne hji with hj | hj
    · have hg := g.property (show D.index (D.coordinates ⟨j, c⟩) <
          D.index (D.coordinates ⟨i, a⟩) by simpa only [index_coordinates] using hj)
      rw [hg, zero_mul]
    · have hh := h.property (show D.index (D.coordinates ⟨i, b⟩) <
          D.index (D.coordinates ⟨j, c⟩) by simpa only [index_coordinates] using hj)
      rw [hh, mul_zero]
  · simp

/-- An invertible diagonal block of a parabolic element. -/
def diagonalBlock (D : BlockDecomposition n) (g : D.parabolic (F := F)) (i) :
    GeneralLinear (D.size i) F where
  val := D.block g.val.val i
  inv := D.block (g⁻¹).val.val i
  val_inv := by rw [← D.block_mul]; simp
  inv_val := by rw [← D.block_mul]; simp

/-- The quotient onto the product of diagonal blocks. -/
def projection (D : BlockDecomposition n) : D.parabolic (F := F) →* D.Levi (F := F) where
  toFun g i := D.diagonalBlock g i
  map_one' := by funext i; apply Units.ext; exact D.block_one i
  map_mul' g h := by funext i; apply Units.ext; exact D.block_mul g h i

/-- Embed the block groups diagonally. -/
def embedding (D : BlockDecomposition n) : D.Levi (F := F) →* GeneralLinear n F :=
  (Units.map
    (((Matrix.reindexRingEquiv F D.coordinates).toRingHom).comp
      (Matrix.blockDiagonal'RingHom (fun i => Fin (D.size i)) F)).toMonoidHom).comp
    MulEquiv.piUnits.symm.toMonoidHom

theorem embedding_apply (D : BlockDecomposition n) (d : D.Levi (F := F))
    (a b : Σ i, Fin (D.size i)) :
    (D.embedding d).val (D.coordinates a) (D.coordinates b) =
      Matrix.blockDiagonal' (fun i => (d i).val) a b := by
  change Matrix.blockDiagonal' (fun i => (d i).val)
    (D.coordinates.symm (D.coordinates a)) (D.coordinates.symm (D.coordinates b)) = _
  simp

theorem embedding_mem (D : BlockDecomposition n) (d : D.Levi (F := F)) :
    D.embedding d ∈ D.parabolic := by
  intro x y hxy
  obtain ⟨⟨i, a⟩, rfl⟩ := D.coordinates.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := D.coordinates.surjective y
  simp only [index_coordinates] at hxy
  rw [D.embedding_apply]
  exact Matrix.blockDiagonal'_apply_ne _ _ _ (ne_of_gt hxy)

/-- The diagonal embedding as a section into the parabolic. -/
def sectionHom (D : BlockDecomposition n) : D.Levi (F := F) →* D.parabolic (F := F) :=
  D.embedding.codRestrict D.parabolic D.embedding_mem

@[simp]
theorem projection_section (D : BlockDecomposition n) (d : D.Levi (F := F)) :
    D.projection (D.sectionHom d) = d := by
  funext i
  apply Units.ext
  ext a b
  change (D.embedding d).val (D.coordinates ⟨i, a⟩) (D.coordinates ⟨i, b⟩) = (d i).val a b
  rw [D.embedding_apply]
  exact Matrix.blockDiagonal'_apply_eq _ _ _ _

theorem projection_surjective (D : BlockDecomposition n) :
    Function.Surjective (D.projection (F := F)) := fun d => ⟨D.sectionHom d, D.projection_section d⟩

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- Parabolic induction with empty blocks allowed. -/
abbrev induction (D : BlockDecomposition n) (σ : Representation k (D.Levi (F := F)) W) :=
  induced D.parabolic (σ.comp D.projection)

/-- The action on the kernel-fixed space for this decomposition. -/
noncomputable abbrev jacquet (D : BlockDecomposition n)
    (ρ : Representation k (GeneralLinear n F) V) :=
  splitJacquet D.projection D.sectionHom (ρ.comp D.parabolic.subtype)

/-- Frobenius reciprocity and Jacquet adjunction for decompositions with empty blocks. -/
noncomputable def adjunction [Finite F] [CharZero k] (D : BlockDecomposition n)
    (ρ : Representation k (GeneralLinear n F) V) (σ : Representation k (D.Levi (F := F)) W) :
    ρ.IntertwiningMap (D.induction σ) ≃ₗ[k] Representation.IntertwiningMap (D.jacquet ρ) σ := by
  let := Fintype.ofFinite (D.projection (F := F)).ker
  exact (inductionHomEquiv ρ (σ.comp D.projection)).trans
    (splitJacquetAdjunction D.projection D.sectionHom D.projection_section
      (ρ.comp D.parabolic.subtype) σ)

@[simp]
theorem parabolic_ofComposition (μ : Composition n) :
    (ofComposition μ).parabolic (F := F) = FiniteGeneralLinear.parabolic μ := rfl

@[simp]
theorem projection_ofComposition (μ : Composition n) :
    (ofComposition μ).projection (F := F) = leviProjection μ := rfl

@[simp]
theorem section_ofComposition (μ : Composition n) :
    (ofComposition μ).sectionHom (F := F) = leviSection μ := rfl

end BlockDecomposition

end FiniteGeneralLinear
