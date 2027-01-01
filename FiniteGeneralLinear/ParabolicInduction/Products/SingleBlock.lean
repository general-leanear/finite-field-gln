module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.BlockNormalization

/-!
# Decompositions with one nonempty block

The parabolic is the whole matrix group. Its diagonal embedding is an
isomorphism and Jacquet restriction is ordinary restriction along this
isomorphism. Empty blocks contribute only trivial groups.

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

/-- Every coordinate belongs to a nonempty block. -/
theorem index_mem_active (x : Fin n) : D.index x ∈ D.active := by
  rw [D.mem_active]
  exact Nat.zero_lt_of_lt (D.coordinates.symm x).2.isLt

/-- If there is at most one positive block, all coordinates have the same index. -/
theorem index_eq_of_card_le_one (hD : D.active.card ≤ 1) (x y : Fin n) :
    D.index x = D.index y :=
  Finset.card_le_one.mp hD _ (D.index_mem_active x) _ (D.index_mem_active y)

variable {F : Type*} [Field F]

/-- A single nonempty block imposes no triangularity condition. -/
theorem parabolic_eq_top (hD : D.active.card ≤ 1) : D.parabolic (F := F) = ⊤ := by
  apply top_unique
  intro g _ x y hxy
  rw [D.index_eq_of_card_le_one hD y x] at hxy
  exact (lt_irrefl _ hxy).elim

/-- Extracting and re-embedding the only nonempty block recovers the matrix. -/
theorem embedding_projection (hD : D.active.card ≤ 1) (g : D.parabolic (F := F)) :
    D.embedding (D.projection g) = g.val := by
  apply Units.ext
  ext x y
  obtain ⟨⟨i, a⟩, rfl⟩ := D.coordinates.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := D.coordinates.surjective y
  have hij : i = j := by
    simpa only [D.index_coordinates] using
      D.index_eq_of_card_le_one hD (D.coordinates ⟨i, a⟩) (D.coordinates ⟨j, b⟩)
  subst j
  rw [D.embedding_apply, Matrix.blockDiagonal'_apply_eq]
  rfl

/-- The diagonal quotient has trivial kernel for one nonempty block. -/
theorem projection_injective (hD : D.active.card ≤ 1) :
    Function.Injective (D.projection (F := F)) := by
  intro g h he
  apply Subtype.ext
  rw [← D.embedding_projection hD g, ← D.embedding_projection hD h, he]

/-- The product of the diagonal groups is the entire ambient group. -/
def embeddingEquiv (hD : D.active.card ≤ 1) : D.Levi (F := F) ≃* GeneralLinear n F :=
  MulEquiv.ofBijective D.embedding
    ⟨fun g h he => by
      have h' := congrArg (D.projection (F := F))
        (show D.sectionHom g = D.sectionHom h from Subtype.ext he)
      simpa only [D.projection_section] using h',
     fun g => ⟨D.projection ⟨g, by rw [D.parabolic_eq_top hD]; trivial⟩,
       D.embedding_projection hD _⟩⟩

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Removing empty blocks from a one-block Jacquet module simply relabels its group. -/
def jacquetSingleBlockEquiv (hD : D.active.card ≤ 1)
    (ρ : Representation k (GeneralLinear n F) V) :
    Representation.Equiv (D.jacquet ρ) (ρ.comp D.embedding) :=
  Representation.Equiv.mk
    { toFun := Subtype.val
      invFun := fun v => ⟨v, by
        intro u
        have hu : u.val = 1 := D.projection_injective hD
          (by simpa only [map_one] using (show D.projection u.val = 1 from u.property))
        change ρ u.val.val v = v
        rw [hu]
        simp⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (by intro g; ext v; rfl)

end FiniteGeneralLinear.BlockDecomposition
