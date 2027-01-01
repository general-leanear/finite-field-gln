module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.UnipotentCoordinates

/-!
# The order of a block-unipotent radical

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

/-- Diagonal-block positions, in block coordinates. -/
def diagonalPositionsEquiv : (Σ i, Fin (D.size i) × Fin (D.size i)) ≃
    {p : Fin n × Fin n // D.index p.1 = D.index p.2} := by
  classical
  let f : (Σ i, Fin (D.size i) × Fin (D.size i)) →
      {p : Fin n × Fin n // D.index p.1 = D.index p.2} := fun a =>
    ⟨(D.coordinates ⟨a.1, a.2.1⟩, D.coordinates ⟨a.1, a.2.2⟩), by simp⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨i, a, b⟩ ⟨j, c, d⟩ h
    have hx := D.coordinates.injective (congrArg (fun p => p.val.1) h)
    have hy := D.coordinates.injective (congrArg (fun p => p.val.2) h)
    cases hx
    cases hy
    rfl
  · rintro ⟨⟨x, y⟩, h⟩
    obtain ⟨⟨i, a⟩, rfl⟩ := D.coordinates.surjective x
    obtain ⟨⟨j, b⟩, rfl⟩ := D.coordinates.surjective y
    simp only [index_coordinates] at h
    subst j
    exact ⟨⟨i, a, b⟩, rfl⟩

/-- The upper and lower off-diagonal blocks have the same number of entries. -/
def lowerPositionsEquiv : D.UpperPositions ≃
    {p : Fin n × Fin n // D.index p.2 < D.index p.1} where
  toFun p := ⟨p.val.swap, p.property⟩
  invFun p := ⟨p.val.swap, p.property⟩
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

/-- Counting all matrix entries separates diagonal blocks and the two triangular halves. -/
theorem square_degree_eq_upper_and_blocks :
    n ^ 2 = 2 * Fintype.card D.UpperPositions + ∑ i, D.size i ^ 2 := by
  classical
  let U := Finset.univ.filter (fun p : Fin n × Fin n => D.index p.1 < D.index p.2)
  let L := Finset.univ.filter (fun p : Fin n × Fin n => D.index p.2 < D.index p.1)
  let E := Finset.univ.filter (fun p : Fin n × Fin n => D.index p.1 = D.index p.2)
  have hUL : Disjoint U L := Finset.disjoint_left.mpr (by
    intro p hp hq
    simp only [U, L, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    omega)
  have hUE : Disjoint (U ∪ L) E := Finset.disjoint_left.mpr (by
    intro p hp hq
    simp only [U, L, E, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    omega)
  have hall : U ∪ L ∪ E = Finset.univ := by
    ext p
    simp only [U, L, E, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    omega
  have hu : U.card = Fintype.card D.UpperPositions := (Fintype.card_subtype _).symm
  have hl : L.card = Fintype.card D.UpperPositions := by
    rw [show L.card = Fintype.card {p : Fin n × Fin n // D.index p.2 < D.index p.1}
      from (Fintype.card_subtype _).symm]
    exact (Fintype.card_congr D.lowerPositionsEquiv).symm
  have hd : E.card = ∑ i, D.size i ^ 2 := by
    rw [show E.card = Fintype.card {p : Fin n × Fin n // D.index p.1 = D.index p.2}
      from (Fintype.card_subtype _).symm,
      ← Fintype.card_congr D.diagonalPositionsEquiv]
    simp [Fintype.card_sigma, Fintype.card_prod, pow_two]
  have hc := congrArg Finset.card hall
  rw [Finset.card_union_of_disjoint hUE, Finset.card_union_of_disjoint hUL, hu, hl, hd] at hc
  simpa [pow_two, Fintype.card_prod, two_mul, add_assoc] using hc.symm

open Classical in
/-- The radical has one freely chosen field entry in each strictly upper position. -/
theorem card_unipotent {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card (D.projection (F := F)).ker = Fintype.card F ^ Fintype.card D.UpperPositions := by
  rw [← Fintype.card_congr (D.upperKernelEquiv (F := F)), Fintype.card_fun]

end FiniteGeneralLinear.BlockDecomposition
