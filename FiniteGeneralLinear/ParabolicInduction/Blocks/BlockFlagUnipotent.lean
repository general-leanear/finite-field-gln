module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.BlockFlags

/-!
# Unipotent action on the block coordinate flag

The kernel of the block projection acts trivially on every graded piece of
the coordinate flag. In entries, its diagonal blocks are identities and its
strictly lower blocks vanish. Applying this to a vector supported through
block `i` shows that its displacement is supported strictly before `i`.
Empty blocks are allowed throughout.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.BlockDecomposition

variable {E : Type*} [Field E] {n : ℕ} (D : BlockDecomposition n)

/-- A trivial diagonal block has the entries of the identity matrix. -/
theorem projection_entry_same_of_eq_one (p : D.parabolic (F := E))
    (x y : Fin n) (hxy : D.index x = D.index y)
    (hp : D.projection p (D.index x) = 1) :
    p.val.val x y = if x = y then 1 else 0 := by
  obtain ⟨⟨i, a⟩, rfl⟩ := D.coordinates.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := D.coordinates.surjective y
  simp only [D.index_coordinates] at hxy
  subst j
  rw [D.index_coordinates] at hp
  have h := congrArg (fun g : GeneralLinear (D.size i) E => g.val a b) hp
  change p.val.val (D.coordinates ⟨i, a⟩) (D.coordinates ⟨i, b⟩) =
    (1 : Matrix (Fin (D.size i)) (Fin (D.size i)) E) a b at h
  simpa only [Matrix.one_apply, D.coordinates.injective.eq_iff, Sigma.mk.inj_iff,
    heq_eq_eq, true_and] using h

/-- Inside one diagonal block, an element of the unipotent kernel has the
entries of the identity matrix. -/
theorem projection_kernel_entry_same (u : (D.projection (F := E)).ker)
    (x y : Fin n) (hxy : D.index x = D.index y) :
    u.val.val.val x y = if x = y then 1 else 0 :=
  D.projection_entry_same_of_eq_one u.val x y hxy (congrFun u.property (D.index x))

/-- If one diagonal block is trivial, displacement of the corresponding
coordinate-flag stage lies strictly below that stage. Other blocks may act. -/
theorem projection_lowers_coordinateFlag (p : D.parabolic (F := E))
    (i : Fin D.length) (hp : D.projection p i = 1)
    (v : Fin n → E) (hv : v ∈ D.coordinateFlag i)
    (x : Fin n) (hx : i ≤ D.index x) :
    (p.val.val.mulVec v - v) x = 0 := by
  classical
  have he : p.val.val.mulVec v x = v x := by
    change (∑ y, p.val.val x y * v y) = v x
    calc
      (∑ y, p.val.val x y * v y) = ∑ y, if x = y then v y else 0 := by
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : i < D.index y
        · simp only [hv y hy, mul_zero, ite_self]
        have hyi : D.index y ≤ i := le_of_not_gt hy
        by_cases hxy : D.index x = D.index y
        · have hxi : D.index x = i := le_antisymm (hxy ▸ hyi) hx
          rw [D.projection_entry_same_of_eq_one p x y hxy (hxi ▸ hp)]
          split_ifs <;> simp
        · have hne : x ≠ y := fun h => hxy (congrArg D.index h)
          rw [ite_eq_right hne]
          rcases lt_or_gt_of_ne hxy with h | h
          · rw [hv y (lt_of_le_of_lt hx h), mul_zero]
          · rw [p.property h, zero_mul]
      _ = v x := by simp
  change p.val.val.mulVec v x - v x = 0
  rw [he, sub_self]

/-- A block-unipotent displacement of a vector supported through block `i`
is supported strictly before that block. -/
theorem projection_kernel_lowers_coordinateFlag (u : (D.projection (F := E)).ker)
    (i : Fin D.length) (v : Fin n → E) (hv : v ∈ D.coordinateFlag i)
    (x : Fin n) (hx : i ≤ D.index x) :
    (u.val.val.val.mulVec v - v) x = 0 :=
  D.projection_lowers_coordinateFlag u.val i (congrFun u.property i) v hv x hx

/-- An invertible matrix lowering every coordinate-flag stage acts
trivially on its graded pieces, hence belongs to the block radical. -/
theorem mem_projection_kernel_of_lowers_coordinateFlag (g : GeneralLinear n E)
    (hg : ∀ i v, v ∈ D.coordinateFlag i → ∀ x, i ≤ D.index x →
      (g.val.mulVec v - v) x = 0) :
    g ∈ (D.projection (F := E)).ker.map D.parabolic.subtype := by
  classical
  have hentry (x y : Fin n) (hxy : D.index y ≤ D.index x) :
      g.val x y = if x = y then 1 else 0 := by
    have hv : Pi.single y (1 : E) ∈ D.coordinateFlag (D.index y) := by
      intro z hz
      have hzy : z ≠ y := fun he => (lt_irrefl _ (he ▸ hz))
      simp [hzy]
    have h := sub_eq_zero.mp (hg (D.index y) (Pi.single y (1 : E)) hv x hxy)
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, eq_comm] using h
  have hp : g ∈ D.parabolic := by
    intro x y hxy
    rw [hentry x y hxy.le, ite_eq_right]
    intro he
    exact lt_irrefl _ (he ▸ hxy)
  refine ⟨⟨g, hp⟩, ?_, rfl⟩
  change D.projection ⟨g, hp⟩ = 1
  funext i
  apply Units.ext
  ext a b
  have he := hentry (D.coordinates ⟨i, a⟩) (D.coordinates ⟨i, b⟩)
    (by simp only [D.index_coordinates, le_refl])
  change g.val (D.coordinates ⟨i, a⟩) (D.coordinates ⟨i, b⟩) =
    (1 : Matrix (Fin (D.size i)) (Fin (D.size i)) E) a b
  simpa only [Matrix.one_apply, D.coordinates.injective.eq_iff,
    Sigma.mk.inj_iff, heq_eq_eq, true_and] using he

end FiniteGeneralLinear.BlockDecomposition
