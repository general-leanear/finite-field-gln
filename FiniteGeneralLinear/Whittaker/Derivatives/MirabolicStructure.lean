module

public import FiniteGeneralLinear.Whittaker.Models.MirabolicSupport
public import FiniteGeneralLinear.FiniteGroup.Jacquet.SplitKernel
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Block coordinates on the mirabolic group

`mirabolic n` has degree `n + 1`. Its quotient onto `GL_n` is split by
the diagonal embedding, and its kernel is the additive group of columns.

## References

- Related mirabolic subgroup and radical characters: Carmon2023,
§4.1, root and pattern subgroups;
  Math738Lectures, Chapter 6, §“Bernstein–Zelevinsky
  derivatives.”
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F : Type*} [Field F] {n : ℕ}

/-- The matrix with blocks `A,x;0,1`. -/
def affineMatrix (A : Matrix (Fin n) (Fin n) F) (x : Fin n → F) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Fin.lastCases (Pi.single (Fin.last n) 1)
    (fun i => Fin.lastCases (x i) (fun j => A i j))

@[simp] theorem affineMatrix_corner (A : Matrix (Fin n) (Fin n) F) (x : Fin n → F)
    (i j : Fin n) : affineMatrix A x i.castSucc j.castSucc = A i j := by
  simp [affineMatrix]

@[simp] theorem affineMatrix_column (A : Matrix (Fin n) (Fin n) F) (x : Fin n → F)
    (i : Fin n) : affineMatrix A x i.castSucc (Fin.last n) = x i := by
  simp [affineMatrix]

@[simp] theorem affineMatrix_last (A : Matrix (Fin n) (Fin n) F) (x : Fin n → F)
    (j : Fin (n + 1)) : affineMatrix A x (Fin.last n) j =
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (Fin.last n) j := by
  simp [affineMatrix, Matrix.one_apply, Pi.single_apply, eq_comm]

@[simp] theorem affineMatrix_one : affineMatrix (1 : Matrix (Fin n) (Fin n) F) 0 = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp
    · simp [Matrix.one_apply]

theorem affineMatrix_mul (A B : Matrix (Fin n) (Fin n) F) (x y : Fin n → F) :
    affineMatrix A x * affineMatrix B y = affineMatrix (A * B) (A.mulVec y + x) := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Matrix.mul_apply, affineMatrix_last]
    change (1 * affineMatrix B y : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (Fin.last n) j = _
    rw [one_mul, affineMatrix_last]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.mulVec, dotProduct]
    · simp [Matrix.mul_apply, Fin.sum_univ_castSucc, eq_comm]

/-- An invertible affine block matrix. -/
def affineElement (g : GeneralLinear n F) (x : Fin n → F) : GeneralLinear (n + 1) F where
  val := affineMatrix g.val x
  inv := affineMatrix g.inv (-(g.inv.mulVec x))
  val_inv := by
    rw [affineMatrix_mul, g.val_inv, Matrix.mulVec_neg, Matrix.mulVec_mulVec, g.val_inv]
    simp
  inv_val := by
    rw [affineMatrix_mul, g.inv_val]
    simp

@[simp] theorem affineElement_val (g : GeneralLinear n F) (x : Fin n → F) :
    (affineElement g x).val = affineMatrix g.val x := rfl

theorem affineElement_mem (g : GeneralLinear n F) (x : Fin n → F) :
    affineElement g x ∈ mirabolic n := by
  funext j
  exact affineMatrix_last _ _ j

theorem mirabolic_last (g : mirabolic (F := F) n) (j : Fin (n + 1)) :
    g.val.val (Fin.last n) j = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
      (Fin.last n) j := congrFun g.property j

theorem mirabolic_matrix (g : mirabolic (F := F) n) :
    g.val.val = affineMatrix (g.val.val.submatrix Fin.castSucc Fin.castSucc)
      (fun i => g.val.val i.castSucc (Fin.last n)) := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [affineMatrix_last, mirabolic_last]
  · refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [Matrix.submatrix]

theorem mirabolic_corner_mul (g h : mirabolic (F := F) n) :
    (g.val.val * h.val.val).submatrix Fin.castSucc Fin.castSucc =
      g.val.val.submatrix Fin.castSucc Fin.castSucc *
        h.val.val.submatrix Fin.castSucc Fin.castSucc := by
  conv_lhs => rw [mirabolic_matrix g, mirabolic_matrix h, affineMatrix_mul]
  ext i j
  exact affineMatrix_corner _ _ i j

/-- The upper left invertible block. -/
def mirabolicQuotient : mirabolic (F := F) n →* GeneralLinear n F where
  toFun g := {
    val := g.val.val.submatrix Fin.castSucc Fin.castSucc
    inv := (g⁻¹).val.val.submatrix Fin.castSucc Fin.castSucc
    val_inv := by
      rw [← mirabolic_corner_mul]
      simp only [← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel,
        Subgroup.coe_one, Units.val_one]
      ext i j
      simp [Matrix.submatrix, Matrix.one_apply]
    inv_val := by
      rw [← mirabolic_corner_mul]
      simp only [← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel,
        Subgroup.coe_one, Units.val_one]
      ext i j
      simp [Matrix.submatrix, Matrix.one_apply] }
  map_one' := by apply Units.ext; ext i j; simp [Matrix.submatrix, Matrix.one_apply]
  map_mul' g h := Units.ext (mirabolic_corner_mul g h)

@[simp] theorem mirabolicQuotient_entry (g : mirabolic (F := F) n) (i j : Fin n) :
    (mirabolicQuotient g).val i j = g.val.val i.castSucc j.castSucc := rfl

/-- Embed `GL_n` diagonally in the mirabolic group of degree `n+1`. -/
def mirabolicSection : GeneralLinear n F →* mirabolic (F := F) n where
  toFun g := ⟨affineElement g 0, affineElement_mem g 0⟩
  map_one' := by apply Subtype.ext; apply Units.ext; exact affineMatrix_one
  map_mul' g h := by
    apply Subtype.ext; apply Units.ext
    change affineMatrix (g.val * h.val) 0 = affineMatrix g.val 0 * affineMatrix h.val 0
    rw [affineMatrix_mul]; simp

@[simp] theorem mirabolicQuotient_section (g : GeneralLinear n F) :
    mirabolicQuotient (mirabolicSection g) = g := by
  apply Units.ext
  ext i j
  exact affineMatrix_corner _ _ i j

/-- The last-column radical, parametrized additively. -/
def radicalEmbedding : Multiplicative (Fin n → F) →* mirabolic (F := F) n where
  toFun x := ⟨affineElement 1 x.toAdd, affineElement_mem 1 x.toAdd⟩
  map_one' := by apply Subtype.ext; apply Units.ext; exact affineMatrix_one
  map_mul' x y := by
    apply Subtype.ext; apply Units.ext
    change affineMatrix 1 (x.toAdd + y.toAdd) =
      affineMatrix 1 x.toAdd * affineMatrix 1 y.toAdd
    rw [affineMatrix_mul]; simp [add_comm]

@[simp] theorem mirabolicQuotient_radical (x : Multiplicative (Fin n → F)) :
    mirabolicQuotient (radicalEmbedding x) = 1 := by
  apply Units.ext; ext i j
  exact affineMatrix_corner _ _ i j

/-- A mirabolic element factors uniquely into its radical and diagonal parts. -/
theorem mirabolic_factor (g : mirabolic (F := F) n) :
    radicalEmbedding (Multiplicative.ofAdd (fun i => g.val.val i.castSucc (Fin.last n))) *
      mirabolicSection (mirabolicQuotient g) = g := by
  apply Subtype.ext; apply Units.ext
  change affineMatrix 1 _ * affineMatrix _ 0 = _
  rw [affineMatrix_mul]
  simpa [mirabolicQuotient] using (mirabolic_matrix g).symm

theorem radicalEmbedding_injective :
    Function.Injective (radicalEmbedding (F := F) (n := n)) := by
  intro x y h
  apply Multiplicative.toAdd.injective
  funext i
  have he := congrArg (fun g : mirabolic (F := F) n => g.val.val i.castSucc (Fin.last n)) h
  simpa [radicalEmbedding] using he

/-- The radical is exactly the kernel of the quotient onto `GL_n`. -/
def radicalEquiv : Multiplicative (Fin n → F) ≃* (mirabolicQuotient (F := F) (n := n)).ker :=
  MulEquiv.ofBijective
    ((radicalEmbedding (F := F) (n := n)).codRestrict _ mirabolicQuotient_radical)
    ⟨fun x y h => radicalEmbedding_injective (congrArg Subtype.val h), by
      intro g
      refine ⟨Multiplicative.ofAdd (fun i => g.val.val.val i.castSucc (Fin.last n)), ?_⟩
      apply Subtype.ext
      have h := mirabolic_factor g.val
      have hg : mirabolicQuotient g.val = 1 := g.property
      rw [hg, map_one, mul_one] at h
      exact h⟩

theorem mirabolic_section_radical (g : GeneralLinear n F) (x : Fin n → F) :
    mirabolicSection g * radicalEmbedding (Multiplicative.ofAdd x) =
      radicalEmbedding (Multiplicative.ofAdd (g.val.mulVec x)) * mirabolicSection g := by
  apply Subtype.ext; apply Units.ext
  change affineMatrix g.val 0 * affineMatrix 1 x =
    affineMatrix 1 (g.val.mulVec x) * affineMatrix g.val 0
  rw [affineMatrix_mul, affineMatrix_mul]
  simp

end FiniteGeneralLinear.Whittaker
