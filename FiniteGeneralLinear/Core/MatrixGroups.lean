module

public import FiniteGeneralLinear.Core.Compositions
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-!
# Matrix groups (§2.3)

The parabolic subgroups are defined by their entries in `GeneralLinear (Fin n) F`.
The diagonal-block homomorphism is constructed explicitly; its kernel gives
the unipotent radical.

## References

- Carmon2023, §2.3, Definitions 2.13–2.14 and 2.16 (triangular
matrices and standard parabolic
  subgroups); Math738Lectures, Chapter 4, “Parabolic induction.”
-/

@[expose] public section

namespace FiniteGeneralLinear

/-- The group `GL_n(F)`, realized as units in the algebra of matrices indexed by `Fin n`. -/
abbrev GeneralLinear (n : ℕ) (F : Type*) [Field F] := Matrix.GeneralLinearGroup (Fin n) F

namespace MatrixShape

variable {F : Type*} {m n : ℕ}

/-- Definition 2.13, with zero-based indices. -/
def UpperLeftDiagonal (i : Fin m) (j : Fin n) : Prop := i.val = j.val

/-- Definition 2.13: the diagonal ending at the lower-right corner. -/
def LowerRightDiagonal (i : Fin m) (j : Fin n) : Prop := m - i.val = n - j.val

/-- Definition 2.14, also for rectangular matrices. -/
def UpperTriangular [Zero F] (A : Matrix (Fin m) (Fin n) F) : Prop :=
  ∀ i j, j.val < i.val → A i j = 0

/-- A rectangular matrix is lower triangular when every entry strictly above the main diagonal is
zero. -/
def LowerTriangular [Zero F] (A : Matrix (Fin m) (Fin n) F) : Prop :=
  ∀ i j, i.val < j.val → A i j = 0

/-- A rectangular matrix is strictly upper triangular when entries on or below the main diagonal
vanish. -/
def StrictlyUpperTriangular [Zero F] (A : Matrix (Fin m) (Fin n) F) : Prop :=
  ∀ i j, j.val ≤ i.val → A i j = 0

/-- A rectangular matrix is strictly lower triangular when entries on or above the main diagonal
vanish. -/
def StrictlyLowerTriangular [Zero F] (A : Matrix (Fin m) (Fin n) F) : Prop :=
  ∀ i j, i.val ≤ j.val → A i j = 0

/-- An upper triangular matrix whose entries on the upper-left diagonal are all one. -/
def UpperUnitriangular [Zero F] [One F] (A : Matrix (Fin m) (Fin n) F) : Prop :=
  UpperTriangular A ∧ ∀ i j, UpperLeftDiagonal i j → A i j = 1

/-- A lower triangular matrix whose entries on the upper-left diagonal are all one. -/
def LowerUnitriangular [Zero F] [One F] (A : Matrix (Fin m) (Fin n) F) : Prop :=
  LowerTriangular A ∧ ∀ i j, UpperLeftDiagonal i j → A i j = 1

theorem square_diagonals (i j : Fin n) :
    LowerRightDiagonal i j ↔ UpperLeftDiagonal i j := by
  unfold LowerRightDiagonal UpperLeftDiagonal
  have := i.isLt
  have := j.isLt
  omega

end MatrixShape

variable {F : Type*} [Field F] {n : ℕ}

/-- A block-triangular subgroup for an arbitrary ordered block-index function. -/
def blockTriangularSubgroup {ι : Type*} [LinearOrder ι] (b : Fin n → ι) :
    Subgroup (GeneralLinear n F) where
  carrier := {g | (g : Matrix (Fin n) (Fin n) F).BlockTriangular b}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' hg hh := hg.mul hh
  inv_mem' := by
    intro g hg
    let := g.invertible
    change (↑g⁻¹ : Matrix (Fin n) (Fin n) F).BlockTriangular b
    simpa only [Matrix.coe_units_inv] using Matrix.blockTriangular_inv_of_blockTriangular hg

/-- Definition 2.16: the standard parabolic `P_μ`. -/
def parabolic (μ : Composition n) : Subgroup (GeneralLinear n F) := blockTriangularSubgroup μ.index

@[simp]
theorem mem_parabolic (μ : Composition n) (g : GeneralLinear n F) :
    g ∈ parabolic μ ↔ ∀ i j, μ.index j < μ.index i → g i j = 0 := Iff.rfl

/-- Definition 2.16: the Levi subgroup `D_μ`, consisting of block diagonal matrices. -/
def levi (μ : Composition n) : Subgroup (GeneralLinear n F) :=
  parabolic μ ⊓ blockTriangularSubgroup (OrderDual.toDual ∘ μ.index)

theorem levi_le_parabolic (μ : Composition n) : levi (F := F) μ ≤ parabolic μ := inf_le_left

/-- Membership in the Levi subgroup means that all off-diagonal blocks vanish. -/
theorem mem_levi (μ : Composition n) (g : GeneralLinear n F) :
    g ∈ levi μ ↔ ∀ i j, μ.index i ≠ μ.index j → g i j = 0 := by
  constructor
  · intro hg i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hg.2 h
    · exact hg.1 h
  · intro hg
    exact ⟨fun _ _ h => hg _ _ (ne_of_gt h), fun _ _ h => hg _ _ (ne_of_lt h)⟩

/-- Extract the `(i,j)` block in the composition `μ`. -/
def matrixBlock (μ : Composition n) (g : Matrix (Fin n) (Fin n) F)
    (i j : Fin μ.length) : Matrix (Fin (μ.blocksFun i)) (Fin (μ.blocksFun j)) F :=
  g.submatrix (μ.embedding i) (μ.embedding j)

@[simp]
theorem matrixBlock_one (μ : Composition n) (i : Fin μ.length) :
    matrixBlock μ (1 : Matrix (Fin n) (Fin n) F) i i = 1 := by
  ext a b
  simp [matrixBlock, Matrix.one_apply, (μ.embedding i).injective.eq_iff]

/-- The diagonal block of a product of upper block-triangular matrices is a product. -/
theorem matrixBlock_mul (μ : Composition n) (g h : parabolic (F := F) μ)
    (i : Fin μ.length) :
    matrixBlock μ (g.val * h.val).val i i =
      matrixBlock μ g.val.val i i * matrixBlock μ h.val.val i i := by
  ext a b
  change (∑ k : Fin n, (g : GeneralLinear n F) (μ.embedding i a) k *
    (h : GeneralLinear n F) k (μ.embedding i b)) = _
  rw [← μ.sum_sum_apply_embedding]
  apply Finset.sum_eq_single i
  · intro j _ hji
    apply Finset.sum_eq_zero
    intro k _
    rcases lt_or_gt_of_ne hji with hj | hj
    · have hg := g.property (show μ.index (μ.embedding j k) <
          μ.index (μ.embedding i a) by simpa only [μ.index_embedding] using hj)
      simp [hg]
    · have hh := h.property (show μ.index (μ.embedding i b) <
          μ.index (μ.embedding j k) by simpa only [μ.index_embedding] using hj)
      simp [hh]
  · simp

/-- An invertible diagonal block of an element of `P_μ`. -/
def diagonalBlock (μ : Composition n) (g : parabolic (F := F) μ) (i : Fin μ.length) :
    GeneralLinear (μ.blocksFun i) F where
  val := matrixBlock μ g.val.val i i
  inv := matrixBlock μ (g⁻¹).val.val i i
  val_inv := by rw [← matrixBlock_mul]; simp
  inv_val := by rw [← matrixBlock_mul]; simp

/-- The diagonal-block quotient `P_μ → ∏ᵢ GL_{μᵢ}`. -/
def leviProjection (μ : Composition n) :
    parabolic (F := F) μ →* (∀ i : Fin μ.length, GeneralLinear (μ.blocksFun i) F) where
  toFun g i := diagonalBlock μ g i
  map_one' := by funext i; apply Units.ext; exact matrixBlock_one μ i
  map_mul' g h := by funext i; apply Units.ext; exact matrixBlock_mul μ g h i

/-- Definition 2.16: the unipotent radical `U_μ`, embedded in `GL_n`. -/
def unipotentRadical (μ : Composition n) : Subgroup (GeneralLinear n F) :=
  (leviProjection (F := F) μ).ker.map (parabolic μ).subtype

theorem unipotentRadical_le_parabolic (μ : Composition n) :
    unipotentRadical (F := F) μ ≤ parabolic μ := by
  rintro g ⟨p, _, rfl⟩
  exact p.property

theorem mem_unipotentRadical (μ : Composition n) (g : GeneralLinear n F) :
    g ∈ unipotentRadical μ ↔
      ∃ hg : g ∈ parabolic μ, leviProjection μ ⟨g, hg⟩ = 1 := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.property, hp⟩
  · rintro ⟨hg, h⟩
    exact ⟨⟨g, hg⟩, h, rfl⟩

/-- The Borel, torus, and maximal upper unipotent subgroup in Definition 2.16. -/
abbrev borel (n : ℕ) : Subgroup (GeneralLinear n F) := parabolic (Composition.ones n)
/-- The diagonal subgroup of `GL_n(F)`, viewed as the Levi subgroup for the composition into
ones. -/
abbrev torus (n : ℕ) : Subgroup (GeneralLinear n F) := levi (Composition.ones n)
/-- The subgroup of upper triangular matrices with diagonal entries one. -/
abbrev upperUnipotent (n : ℕ) : Subgroup (GeneralLinear n F) :=
  unipotentRadical (Composition.ones n)

end FiniteGeneralLinear
