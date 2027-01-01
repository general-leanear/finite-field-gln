module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.BlockDecomposition
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Two-block decompositions in arbitrary coordinates

Both blocks may be empty. The coordinate equivalence lets the same parabolic
construction describe a chosen subspace and its complement.

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.BlockDecomposition

/-- The two block sizes. -/
abbrev twoSizes (a b : ℕ) : Fin 2 → ℕ := Fin.cases a (fun _ => b)

/-- Turn the dependent pair of block indices into a disjoint union. -/
def twoCoordinates (a b : ℕ) : (Σ i, Fin (twoSizes a b i)) ≃ Fin a ⊕ Fin b where
  toFun x := Fin.cases (fun y => Sum.inl y) (fun _ y => Sum.inr y) x.1 x.2
  invFun := Sum.elim (fun x => ⟨0, x⟩) (fun x => ⟨1, x⟩)
  left_inv := by rintro ⟨i, x⟩; fin_cases i <;> rfl
  right_inv := by rintro (x | x) <;> rfl

/-- Two blocks with a specified coordinate system. -/
abbrev two {n a b : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n) : BlockDecomposition n where
  length := 2
  size := twoSizes a b
  coordinates := (twoCoordinates a b).trans e

theorem two_coordinates_zero {n a b : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n) (x : Fin a) :
    (two e).coordinates ⟨0, x⟩ = e (Sum.inl x) := rfl

theorem two_coordinates_one {n a b : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n) (x : Fin b) :
    (two e).coordinates ⟨1, x⟩ = e (Sum.inr x) := rfl

@[simp]
theorem two_index_inl {n a b : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n) (x : Fin a) :
    (two e).index (e (.inl x)) = 0 := by
  simp [index, two, twoCoordinates]

@[simp]
theorem two_index_inr {n a b : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n) (x : Fin b) :
    (two e).index (e (.inr x)) = 1 := by
  simp [index, two, twoCoordinates]

variable {F : Type*} [Field F] {n a b : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n)

/-- The two-factor Levi, with its dependent product replaced by an ordinary product. -/
def twoLeviEquiv : (two e).Levi (F := F) ≃* GeneralLinear a F × GeneralLinear b F where
  toEquiv := piFinTwoEquiv (fun i => GeneralLinear (twoSizes a b i) F)
  map_mul' _ _ := rfl

@[simp]
theorem twoLeviEquiv_apply (g : (two e).Levi (F := F)) :
    twoLeviEquiv e g = (g 0, g 1) := rfl

/-- Reindex a matrix into its two blocks. -/
def twoMatrix (X : Matrix (Fin n) (Fin n) F) : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) F :=
  X.submatrix e e

/-- Upper block triangularity is precisely vanishing of the lower-left block. -/
theorem mem_two_parabolic (g : GeneralLinear n F) :
    g ∈ (two e).parabolic ↔ (twoMatrix e g.val).toBlocks₂₁ = 0 := by
  constructor
  · intro hg
    ext x y
    exact hg (show (two e).index (e (.inl y)) < (two e).index (e (.inr x)) by
      simp)
  · intro hg x y hxy
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    cases x with
    | inl x => cases y <;> simp at hxy
    | inr x => cases y with
      | inl y => exact congrFun (congrFun hg x) y
      | inr y => simp at hxy

end FiniteGeneralLinear.BlockDecomposition
