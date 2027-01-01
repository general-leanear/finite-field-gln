module

public import FiniteGeneralLinear.Whittaker.Characters.InitialBlock
public import FiniteGeneralLinear.Whittaker.Characters.CharacterDetermination

/-! # The initial-block projection of the upper unipotent group

The parabolic quotient supplies the projection as a group homomorphism.
Its section is the initial-block embedding used in the derivative and
Zelevinsky extension arguments.

## References

- Related Whittaker projection in parabolic induction: Math738Lectures, Theorem 6.10 and Corollary
  6.12.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F : Type*} [Field F] {m n : ℕ}

theorem upperUnipotent_mem_initialParabolic (h : m ≤ n)
    (u : upperUnipotent (F := F) n) :
    u.val ∈ (BlockDecomposition.two (initialCoordinates h)).parabolic := by
  apply (BlockDecomposition.mem_two_parabolic _ _).mpr
  apply Matrix.ext
  intro i j
  change u.val.val (initialCoordinates h (.inr i)) (initialCoordinates h (.inl j)) = 0
  apply upperUnipotent_below
  change j.val < m + i.val
  have hj := j.isLt
  omega

/-- Include the upper unipotent group in the parabolic stabilizing the initial block of size `m`. -/
def unipotentToInitialParabolic (h : m ≤ n) :
    upperUnipotent (F := F) n →*
      (BlockDecomposition.two (initialCoordinates h)).parabolic (F := F) :=
  (upperUnipotent n).subtype.codRestrict _ (upperUnipotent_mem_initialParabolic h)

/-- Project an upper unipotent matrix onto its initial `m × m` general-linear block. -/
def initialProjectionGL (h : m ≤ n) : upperUnipotent (F := F) n →* GeneralLinear m F where
  toFun u := (BlockDecomposition.two (initialCoordinates h)).projection
    (unipotentToInitialParabolic h u) 0
  map_one' := congrFun
    ((BlockDecomposition.two (initialCoordinates h)).projection (F := F)).map_one 0
  map_mul' u v := congrFun
    ((BlockDecomposition.two (initialCoordinates h)).projection.map_mul
      (unipotentToInitialParabolic h u) (unipotentToInitialParabolic h v)) 0

@[simp] theorem initialProjectionGL_entry (h : m ≤ n) (u : upperUnipotent (F := F) n)
    (i j : Fin m) :
    (initialProjectionGL h u).val i j = u.val.val (i.castLE h) (j.castLE h) := rfl

/-- Project an upper unipotent matrix onto the upper unipotent group of its initial block. -/
def unipotentInitialProjection (h : m ≤ n) :
    upperUnipotent (F := F) n →* upperUnipotent (F := F) m :=
  (initialProjectionGL h).codRestrict _ (fun u => (mem_upperUnipotent_iff _).mpr
    ⟨fun i j hji => by
      rw [initialProjectionGL_entry]
      exact upperUnipotent_below u _ _ hji,
      fun i => by rw [initialProjectionGL_entry]; exact upperUnipotent_diag u _⟩)

@[simp] theorem unipotentInitialProjection_entry (h : m ≤ n)
    (u : upperUnipotent (F := F) n) (i j : Fin m) :
    (unipotentInitialProjection h u).val.val i j = u.val.val (i.castLE h) (j.castLE h) := rfl

@[simp] theorem unipotentInitialProjection_section (h : m ≤ n)
    (u : upperUnipotent (F := F) m) :
    unipotentInitialProjection h (unipotentFirstBlock h u) = u := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  rw [unipotentInitialProjection_entry]
  change (firstBlockEmbedding h u.val).val (i.castLE h) (j.castLE h) = u.val.val i j
  rw [firstBlockEmbedding_entry, dite_eq_left ⟨i.isLt, j.isLt⟩]
  rfl

theorem unipotentInitialProjection_root (h : m ≤ n) (i j : Fin n) (hij : i < j)
    (hi : i.val < m) (hj : j.val < m) (t : F) :
    unipotentInitialProjection h (rootElement i j hij t) =
      rootElement ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij t := by
  apply Subtype.ext
  apply Units.ext
  ext a b
  rw [unipotentInitialProjection_entry]
  simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply, Fin.ext_iff]

theorem unipotentInitialProjection_root_outside (h : m ≤ n)
    (i j : Fin n) (hij : i < j) (hj : m ≤ j.val) (t : F) :
    unipotentInitialProjection h (rootElement i j hij t) = 1 := by
  apply Subtype.ext
  apply Units.ext
  ext a b
  rw [unipotentInitialProjection_entry]
  have hne : j ≠ b.castLE h := by
    intro he
    have hh := congrArg Fin.val he
    change j.val = b.val at hh
    have hb := b.isLt
    omega
  simp [Matrix.transvection, hne, Matrix.one_apply, Fin.ext_iff]

theorem unipotentFirstBlock_root (h : m ≤ n) (i j : Fin m) (hij : i < j) (t : F) :
    unipotentFirstBlock h (rootElement i j hij t) =
      rootElement (i.castLE h) (j.castLE h) hij t := by
  induction n, h using Nat.le_induction with
  | base =>
    apply Subtype.ext
    exact firstBlockEmbedding_self _
  | succ n hn ih =>
    have he : unipotentFirstBlock (Nat.le_trans hn (Nat.le_succ n)) (rootElement i j hij t) =
        unipotentSection (unipotentFirstBlock hn (rootElement i j hij t)) :=
      Subtype.ext (firstBlockEmbedding_succ hn (rootElement i j hij t).val)
    rw [he, ih, unipotentSection_rootElement]
    rfl

theorem unipotentFirstBlock_projection_root (h : m ≤ n) (i j : Fin n) (hij : i < j)
    (hi : i.val < m) (hj : j.val < m) (t : F) :
    unipotentFirstBlock h (unipotentInitialProjection h (rootElement i j hij t)) =
      rootElement i j hij t := by
  rw [unipotentInitialProjection_root h i j hij hi hj, unipotentFirstBlock_root]
  rfl

end FiniteGeneralLinear.Whittaker
