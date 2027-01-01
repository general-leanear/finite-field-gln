module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.UnipotentCoordinates

/-!
# Determinants in block parabolics

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.BlockDecomposition

variable {n : ℕ} (D : BlockDecomposition n)

/-- A block's coordinates are precisely the corresponding fiber of `index`. -/
def indexFiberEquiv (i : Fin D.length) : Fin (D.size i) ≃ {x : Fin n // D.index x = i} := by
  apply Equiv.ofBijective (fun a => ⟨D.coordinates ⟨i, a⟩, D.index_coordinates i a⟩)
  constructor
  · intro a b h
    have he := D.coordinates.injective (congrArg Subtype.val h)
    simpa using he
  · rintro ⟨x, hx⟩
    obtain ⟨⟨j, a⟩, rfl⟩ := D.coordinates.surjective x
    simp only [index_coordinates] at hx
    subst j
    exact ⟨a, rfl⟩

variable {F : Type*} [Field F]

/-- The determinant of an upper block triangular matrix is the product of its block determinants. -/
theorem determinant_eq_prod_blocks (X : Matrix (Fin n) (Fin n) F)
    (hX : X.BlockTriangular D.index) : X.det = ∏ i, (D.block X i).det := by
  classical
  rw [hX.det]
  calc
    ∏ i ∈ Finset.univ.image D.index, (X.toSquareBlock D.index i).det =
        ∏ i, (X.toSquareBlock D.index i).det := by
      apply Finset.prod_subset (Finset.subset_univ _)
      intro i _ hi
      let : IsEmpty {x : Fin n // D.index x = i} := ⟨fun x =>
        hi (Finset.mem_image.mpr ⟨x.val, Finset.mem_univ _, x.property⟩)⟩
      simp
    _ = ∏ i, (D.block X i).det := by
      apply Finset.prod_congr rfl
      intro i _
      exact (Matrix.det_submatrix_equiv_self (D.indexFiberEquiv i)
        (X.toSquareBlock D.index i)).symm

/-- Determinant is the product of the determinant characters on the Levi quotient. -/
theorem determinant_projection (p : D.parabolic (F := F)) :
    Matrix.GeneralLinearGroup.det p.val =
      ∏ i, Matrix.GeneralLinearGroup.det (D.projection p i) := by
  apply Units.ext
  simp only [Units.coe_prod, Matrix.GeneralLinearGroup.val_det_apply]
  exact D.determinant_eq_prod_blocks p.val.val p.property

/-- Every element of the unipotent radical has determinant one. -/
theorem determinant_kernel (u : (D.projection (F := F)).ker) :
    Matrix.GeneralLinearGroup.det u.val.val = 1 := by
  rw [D.determinant_projection]
  have hu : D.projection u.val = 1 := u.property
  simp [hu]

end FiniteGeneralLinear.BlockDecomposition

namespace FiniteGeneralLinear

variable {F : Type*} [Field F] {n : ℕ}

/-- Every element of the standard unipotent radical has determinant one. -/
theorem determinant_unipotent (μ : Composition n) (u : unipotentRadical (F := F) μ) :
    Matrix.GeneralLinearGroup.det u.val = 1 := by
  obtain ⟨p, hp, he⟩ := u.property
  rw [← he]
  exact (BlockDecomposition.ofComposition μ).determinant_kernel ⟨p, hp⟩

end FiniteGeneralLinear
