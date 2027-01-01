module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.BlockDecomposition
public import Mathlib.Order.Sigma

/-!
# Refining ordered block decompositions

The parabolic for a refinement is the inverse image, under the coarse diagonal
quotient, of the product of the finer parabolics. The construction allows empty
blocks and arbitrary coordinates within each block.

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.BlockDecomposition

variable {n : ℕ} (D : BlockDecomposition n) (E : ∀ i, BlockDecomposition (D.size i))

/-- Labels of the refined blocks, ordered first by coarse block and then by fine block. -/
abbrev RefinedLabels := Σₗ i, Fin (E i).length

/-- Increasing enumeration of the refined labels. -/
def refinementOrder : Fin (Fintype.card (D.RefinedLabels E)) ≃o D.RefinedLabels E :=
  Fintype.orderIsoFinOfCardEq _ rfl

/-- Enumerating refined blocks and then their coordinates. -/
abbrev refinementCoordinates :
    (Σ a : Fin (Fintype.card (D.RefinedLabels E)),
      Fin ((E (D.refinementOrder E a).1).size (D.refinementOrder E a).2)) ≃ Fin n :=
  (Equiv.sigmaCongrLeft (D.refinementOrder E).toEquiv).trans
    ((Equiv.sigmaAssoc (fun i j => Fin ((E i).size j))).trans
      ((Equiv.sigmaCongrRight (fun i => (E i).coordinates)).trans D.coordinates))

/-- Flatten a family of ordered decompositions into one ordered decomposition. -/
abbrev refine : BlockDecomposition n where
  length := Fintype.card (D.RefinedLabels E)
  size a := (E (D.refinementOrder E a).1).size (D.refinementOrder E a).2
  coordinates := D.refinementCoordinates E

/-- The refined index, expressed in the original pair of block labels. -/
theorem refine_index (i) (a : Fin (D.size i)) :
    D.refinementOrder E ((D.refine E).index (D.coordinates ⟨i, a⟩)) =
      toLex ⟨i, (E i).index a⟩ := by
  let block (x : Σ i, Fin (D.size i)) : D.RefinedLabels E :=
    toLex ⟨x.1, ((E x.1).coordinates.symm x.2).1⟩
  have forward (z : Σ a, Fin ((D.refine E).size a)) :
      block (D.coordinates.symm ((D.refine E).coordinates z)) =
        D.refinementOrder E z.1 := by
    have coordinates : D.coordinates.symm ((D.refine E).coordinates z) =
        ⟨(D.refinementOrder E z.1).1,
          (E (D.refinementOrder E z.1).1).coordinates
            ⟨(D.refinementOrder E z.1).2, z.2⟩⟩ := by
      change D.coordinates.symm (D.coordinates _) = _
      exact D.coordinates.symm_apply_apply _
    dsimp only [block]
    rw [coordinates]
    simp only [Equiv.symm_apply_apply]
    cases D.refinementOrder E z.1
    rfl
  have result := forward ((D.refine E).coordinates.symm (D.coordinates ⟨i, a⟩))
  simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply, block, index]
    using result.symm

variable {F : Type*} [Field F]

/-- Refined triangularity implies coarse triangularity. -/
theorem refine_parabolic_le : (D.refine E).parabolic (F := F) ≤ D.parabolic := by
  intro g hg x y hxy
  obtain ⟨⟨i, a⟩, rfl⟩ := D.coordinates.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := D.coordinates.surjective y
  simp only [D.index_coordinates] at hxy
  apply hg
  apply (D.refinementOrder E).lt_iff_lt.mp
  rw [D.refine_index, D.refine_index]
  exact Sigma.Lex.left _ _ hxy

/-- The coarse diagonal blocks of a refined parabolic element lie in the fine parabolics. -/
theorem refine_diagonal_mem (g : (D.refine E).parabolic (F := F)) (i) :
    D.diagonalBlock ⟨g.val, D.refine_parabolic_le E g.property⟩ i ∈ (E i).parabolic := by
  intro a b hab
  apply g.property
  apply (D.refinementOrder E).lt_iff_lt.mp
  rw [D.refine_index, D.refine_index]
  exact Sigma.Lex.right _ _ hab

/-- Conversely, coarse triangularity and triangular diagonal blocks imply refined triangularity. -/
theorem mem_refine_parabolic (g : D.parabolic (F := F))
    (hg : ∀ i, D.diagonalBlock g i ∈ (E i).parabolic) : g.val ∈ (D.refine E).parabolic := by
  intro x y hxy
  obtain ⟨⟨i, a⟩, rfl⟩ := D.coordinates.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := D.coordinates.surjective y
  have h := (D.refinementOrder E).lt_iff_lt.mpr hxy
  rw [D.refine_index, D.refine_index, Sigma.Lex.lt_def] at h
  rcases h with hij | ⟨hij, hab⟩
  · apply g.property
    simpa only [D.index_coordinates] using (show j < i from hij)
  · change j = i at hij
    subst j
    exact hg i hab

/-- The product of the fine parabolics, as a subgroup of the coarse Levi. -/
def refinementSubgroup : Subgroup (D.Levi (F := F)) :=
  Subgroup.pi Set.univ (fun i => (E i).parabolic)

/-- The refined parabolic is the inverse image of the fine parabolics in the coarse Levi. -/
def refinementParabolicEquiv :
    (D.refine E).parabolic (F := F) ≃* (D.refinementSubgroup (F := F) E).comap D.projection where
  toFun g := ⟨⟨g.val, D.refine_parabolic_le E g.property⟩,
    fun i _ => D.refine_diagonal_mem E g i⟩
  invFun g := ⟨g.val.val, D.mem_refine_parabolic E g.val (fun i => g.property i (Set.mem_univ i))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Coordinates on the product of the fine parabolic subgroups. -/
def refinementSubgroupEquiv :
    (∀ i, (E i).parabolic (F := F)) ≃* D.refinementSubgroup (F := F) E where
  toFun p := ⟨fun i => (p i).val, fun i _ => (p i).property⟩
  invFun p i := ⟨p.val i, p.property i (Set.mem_univ i)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Regroup the refined Levi blocks by their coarse labels. -/
def refinementLeviEquiv : (D.refine E).Levi (F := F) ≃* (∀ i, (E i).Levi (F := F)) :=
  ({ toEquiv := (Equiv.piCurry (fun i j => GeneralLinear ((E i).size j) F)).symm.trans
      (Equiv.piCongrLeft (fun a : D.RefinedLabels E => GeneralLinear ((E a.1).size a.2) F)
        (D.refinementOrder E).toEquiv).symm
     map_mul' := fun _ _ => rfl } :
      (∀ i, (E i).Levi (F := F)) ≃* (D.refine E).Levi (F := F)).symm

/-- The inverse refined Levi equivalence regroups the finer diagonal blocks by the refinement
order. -/
@[simp]
theorem refinementLeviEquiv_symm_apply (d : ∀ i, (E i).Levi (F := F)) (a) :
    (D.refinementLeviEquiv E).symm d a = d (D.refinementOrder E a).1
      (D.refinementOrder E a).2 := rfl

/-- The quotient of the refined parabolic onto the product of finer parabolics. -/
def refinementQuotient :
    (D.refine E).parabolic (F := F) →* (∀ i, (E i).parabolic (F := F)) where
  toFun g i := ⟨D.diagonalBlock ⟨g.val, D.refine_parabolic_le E g.property⟩ i,
    D.refine_diagonal_mem E g i⟩
  map_one' := by funext i; apply Subtype.ext; exact congrFun D.projection.map_one i
  map_mul' g h := by
    funext i
    apply Subtype.ext
    exact congrFun (D.projection.map_mul
      ⟨g.val, D.refine_parabolic_le E g.property⟩
      ⟨h.val, D.refine_parabolic_le E h.property⟩) i

/-- Fine diagonal projection is compatible with regrouping the refined Levi. -/
theorem refinement_projection (g : (D.refine E).parabolic (F := F)) :
    D.refinementLeviEquiv E ((D.refine E).projection g) =
      MonoidHom.piMap (fun i => (E i).projection) (D.refinementQuotient E g) := by
  apply (D.refinementLeviEquiv E).symm.injective
  rw [MulEquiv.symm_apply_apply]
  funext a
  apply Units.ext
  ext x y
  rfl

end FiniteGeneralLinear.BlockDecomposition
