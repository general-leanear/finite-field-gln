module

public import FiniteGeneralLinear.ParabolicInduction.Mackey.ParabolicMackey
public import FiniteGeneralLinear.Core.LeviDecomposition

/-!
# The intersection groups in parabolic Mackey theory

In the coordinates of a parameter matrix `A`, the intersection
`P_μ ∩ w_A P_ν w_A⁻¹` is upper triangular in both block indices. Its diagonal
cells have sizes `Aᵢⱼ`, including zero sizes as in Remark 3.10.

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

namespace FiniteGeneralLinear.ParameterMatrix

open scoped BigOperators

variable {F : Type*} [Field F] {n : ℕ} {μ ν : Composition n}

/-- The subgroup occurring in the `A`-summand of the parabolic Mackey formula. -/
def intersection (A : ParameterMatrix μ ν) : Subgroup (GeneralLinear n F) :=
  conjugateIntersection (parabolic ν) (parabolic μ) A.representative

theorem inverse_conjugate_entry (A : ParameterMatrix μ ν) (g : GeneralLinear n F)
    (c d : A.Cell) :
    ((A.representative⁻¹ * g * A.representative).val)
      (A.columnEquiv c) (A.columnEquiv d) = g.val (A.rowEquiv c) (A.rowEquiv d) := by
  have h := A.conjugate_entry (A.representative⁻¹ * g * A.representative).val c d
  change (A.representative * (A.representative⁻¹ * g * A.representative) *
    A.representative⁻¹).val (A.rowEquiv c) (A.rowEquiv d) = _ at h
  have he : A.representative * (A.representative⁻¹ * g * A.representative) *
      A.representative⁻¹ = g := by group
  rw [he] at h
  exact h.symm

/-- The simultaneous block-triangularity condition in the proof of Theorem 3.15. -/
theorem mem_intersection (A : ParameterMatrix μ ν) (g : GeneralLinear n F) :
    g ∈ A.intersection ↔ ∀ c d : A.Cell,
      d.1 < c.1 ∨ d.2.1 < c.2.1 → g.val (A.rowEquiv c) (A.rowEquiv d) = 0 := by
  have hmem : g ∈ A.intersection ↔ g ∈ parabolic μ ∧
      A.representative⁻¹ * g * A.representative ∈ parabolic ν := by
    change g ∈ parabolic μ ∧ (MulAut.conj A.representative⁻¹) g ∈ parabolic ν ↔ _
    simp only [MulAut.conj_apply, inv_inv]
  rw [hmem]
  constructor
  · rintro ⟨hμ, hν⟩ c d (h | h)
    · exact hμ (by simpa only [A.rowEquiv_index] using h)
    · rw [← A.inverse_conjugate_entry g c d]
      exact hν (by simpa only [A.columnEquiv_index] using h)
  · intro h
    constructor
    · intro x y hxy
      obtain ⟨c, rfl⟩ := A.rowEquiv.surjective x
      obtain ⟨d, rfl⟩ := A.rowEquiv.surjective y
      apply h c d
      exact Or.inl (by simpa only [A.rowEquiv_index] using hxy)
    · intro x y hxy
      obtain ⟨c, rfl⟩ := A.columnEquiv.surjective x
      obtain ⟨d, rfl⟩ := A.columnEquiv.surjective y
      rw [A.inverse_conjugate_entry]
      apply h c d
      exact Or.inr (by simpa only [A.columnEquiv_index] using hxy)

/-- Extract a diagonal cell in the refined block structure. -/
def cellBlock (A : ParameterMatrix μ ν) (g : Matrix (Fin n) (Fin n) F)
    (i : Fin μ.length) (j : Fin ν.length) : Matrix (Fin (A i j)) (Fin (A i j)) F :=
  g.submatrix (fun a => A.rowEquiv ⟨i, j, a⟩) (fun b => A.rowEquiv ⟨i, j, b⟩)

@[simp]
theorem cellBlock_one (A : ParameterMatrix μ ν) (i j) :
    A.cellBlock (1 : Matrix (Fin n) (Fin n) F) i j = 1 := by
  ext a b
  simp [cellBlock, Matrix.one_apply, A.rowEquiv.injective.eq_iff]

/-- Diagonal cells multiply independently in the intersection group. -/
theorem cellBlock_mul (A : ParameterMatrix μ ν) (g h : A.intersection (F := F)) (i j) :
    A.cellBlock (g.val * h.val).val i j =
      A.cellBlock g.val.val i j * A.cellBlock h.val.val i j := by
  ext a b
  change (∑ x : Fin n, g.val.val (A.rowEquiv ⟨i, j, a⟩) x *
    h.val.val x (A.rowEquiv ⟨i, j, b⟩)) = _
  rw [← Equiv.sum_comp A.rowEquiv]
  simp only [Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rfl
    · intro l _ hlj
      apply Finset.sum_eq_zero
      intro c _
      rcases lt_or_gt_of_ne hlj with hlt | hgt
      · rw [(A.mem_intersection g.val).mp g.property _ _ (Or.inr hlt), zero_mul]
      · rw [(A.mem_intersection h.val).mp h.property _ _ (Or.inr hgt), mul_zero]
    · simp
  · intro k _ hki
    apply Finset.sum_eq_zero
    intro l _
    apply Finset.sum_eq_zero
    intro c _
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [(A.mem_intersection g.val).mp g.property _ _ (Or.inl hlt), zero_mul]
    · rw [(A.mem_intersection h.val).mp h.property _ _ (Or.inl hgt), mul_zero]
  · simp

/-- A diagonal cell of an intersection element is invertible. -/
def cellDiagonalBlock (A : ParameterMatrix μ ν) (g : A.intersection (F := F)) (i j) :
    GeneralLinear (A i j) F where
  val := A.cellBlock g.val.val i j
  inv := A.cellBlock (g⁻¹).val.val i j
  val_inv := by rw [← A.cellBlock_mul]; simp
  inv_val := by rw [← A.cellBlock_mul]; simp

/-- The common diagonal-cell quotient in the proof of Theorem 3.15. -/
def cellProjection (A : ParameterMatrix μ ν) :
    A.intersection (F := F) →*
      (∀ i : Fin μ.length, ∀ j : Fin ν.length, GeneralLinear (A i j) F) where
  toFun g i j := A.cellDiagonalBlock g i j
  map_one' := by
    funext i j
    apply Units.ext
    exact A.cellBlock_one i j
  map_mul' g h := by
    funext i j
    apply Units.ext
    exact A.cellBlock_mul g h i j

/-- Flatten the two cell indices into one index for the block-diagonal construction. -/
def flatCellEquiv (A : ParameterMatrix μ ν) :
    (Σ p : Fin μ.length × Fin ν.length, Fin (A p.1 p.2)) ≃ A.Cell where
  toFun c := ⟨c.1.1, c.1.2, c.2⟩
  invFun c := ⟨(c.1, c.2.1), c.2.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Embed the product of all diagonal-cell groups, with zero-sized cells included. -/
def cellEmbedding (A : ParameterMatrix μ ν) :
    (∀ i : Fin μ.length, ∀ j : Fin ν.length, GeneralLinear (A i j) F) →* GeneralLinear n F :=
  ((Units.map
    (((Matrix.reindexRingEquiv F (A.flatCellEquiv.trans A.rowEquiv)).toRingHom).comp
      (Matrix.blockDiagonal'RingHom (fun p : Fin μ.length × Fin ν.length =>
        Fin (A p.1 p.2)) F)).toMonoidHom).comp MulEquiv.piUnits.symm.toMonoidHom).comp
      { toFun := fun d p => d p.1 p.2
        map_one' := rfl
        map_mul' := fun _ _ => rfl }

theorem cellEmbedding_apply (A : ParameterMatrix μ ν)
    (d : ∀ i : Fin μ.length, ∀ j : Fin ν.length, GeneralLinear (A i j) F)
    (c e : A.Cell) :
    (A.cellEmbedding d).val (A.rowEquiv c) (A.rowEquiv e) =
      Matrix.blockDiagonal' (fun p : Fin μ.length × Fin ν.length => (d p.1 p.2).val)
        ⟨(c.1, c.2.1), c.2.2⟩ ⟨(e.1, e.2.1), e.2.2⟩ := by
  change Matrix.blockDiagonal' (fun p : Fin μ.length × Fin ν.length => (d p.1 p.2).val)
    (A.flatCellEquiv.symm (A.rowEquiv.symm (A.rowEquiv c)))
    (A.flatCellEquiv.symm (A.rowEquiv.symm (A.rowEquiv e))) = _
  simp only [Equiv.symm_apply_apply]
  rfl

theorem cellEmbedding_mem_intersection (A : ParameterMatrix μ ν)
    (d : ∀ i : Fin μ.length, ∀ j : Fin ν.length, GeneralLinear (A i j) F) :
    A.cellEmbedding d ∈ A.intersection := by
  apply (A.mem_intersection _).mpr
  intro c e h
  rw [A.cellEmbedding_apply]
  apply Matrix.blockDiagonal'_apply_ne
  intro he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  change c.1 = e.1 at h₁
  change c.2.1 = e.2.1 at h₂
  rcases h with h | h <;> omega

/-- The common diagonal embedding as a map into the intersection group. -/
def cellSection (A : ParameterMatrix μ ν) :
    (∀ i : Fin μ.length, ∀ j : Fin ν.length, GeneralLinear (A i j) F) →*
      A.intersection (F := F) :=
  (A.cellEmbedding).codRestrict A.intersection (A.cellEmbedding_mem_intersection)

@[simp]
theorem cellProjection_section (A : ParameterMatrix μ ν)
    (d : ∀ i : Fin μ.length, ∀ j : Fin ν.length, GeneralLinear (A i j) F) :
    A.cellProjection (A.cellSection d) = d := by
  funext i j
  apply Units.ext
  ext a b
  change (A.cellEmbedding d).val (A.rowEquiv ⟨i, j, a⟩)
    (A.rowEquiv ⟨i, j, b⟩) = (d i j).val a b
  rw [A.cellEmbedding_apply]
  exact Matrix.blockDiagonal'_apply_eq _ _ _ _

theorem cellProjection_surjective (A : ParameterMatrix μ ν) :
    Function.Surjective (A.cellProjection (F := F)) :=
  fun d => ⟨A.cellSection d, A.cellProjection_section d⟩

end FiniteGeneralLinear.ParameterMatrix
