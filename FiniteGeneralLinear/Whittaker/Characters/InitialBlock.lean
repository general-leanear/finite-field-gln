module

public import FiniteGeneralLinear.Whittaker.Derivatives.DerivativeEmbedding
public import FiniteGeneralLinear.Whittaker.Characters.UnipotentRecursion

/-! # Whittaker characters on an initial general linear block

## References

- Related open-cell block support for parabolic Whittaker vectors: Math738Lectures, Theorem 6.10
  and its proof.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F : Type*} [Field F] {m n : ℕ}

theorem firstBlockEmbedding_injective (h : m ≤ n) :
    Function.Injective (firstBlockEmbedding (F := F) h) := by
  intro g k he
  apply Units.ext
  ext i j
  have hx := congrArg (fun a : GeneralLinear n F =>
    a.val (initialCoordinates h (.inl i)) (initialCoordinates h (.inl j))) he
  simpa only [firstBlockEmbedding_inl_inl] using hx

/-- Appending an identity row and column commutes with an initial-block embedding. -/
theorem firstBlockEmbedding_succ (h : m ≤ n) (g : GeneralLinear m F) :
    firstBlockEmbedding (Nat.le_trans h (Nat.le_succ n)) g =
      affineElement (firstBlockEmbedding h g) 0 := by
  apply Units.ext
  ext i j
  change (firstBlockEmbedding _ g).val i j = affineMatrix (firstBlockEmbedding h g).val 0 i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [firstBlockEmbedding_entry, Nat.not_lt.mpr h]
    · simp [firstBlockEmbedding_entry, Nat.not_lt.mpr h]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [firstBlockEmbedding_entry, Nat.not_lt.mpr h]
    · rw [affineMatrix_corner, firstBlockEmbedding_entry, firstBlockEmbedding_entry]
      by_cases hij : i.val < m ∧ j.val < m <;>
        simp [hij, Matrix.one_apply, Fin.ext_iff]

theorem firstBlockEmbedding_mem_upperUnipotent_iff (h : m ≤ n) (g : GeneralLinear m F) :
    firstBlockEmbedding h g ∈ upperUnipotent n ↔ g ∈ upperUnipotent m := by
  constructor
  · intro hg
    apply (mem_upperUnipotent_iff g).mpr
    constructor
    · intro i j hij
      have he := upperUnipotent_below ⟨firstBlockEmbedding h g, hg⟩
        (initialCoordinates h (.inl i)) (initialCoordinates h (.inl j)) hij
      simpa only [firstBlockEmbedding_inl_inl] using he
    · intro i
      have he := upperUnipotent_diag ⟨firstBlockEmbedding h g, hg⟩ (initialCoordinates h (.inl i))
      simpa only [firstBlockEmbedding_inl_inl] using he
  · intro hg
    apply (mem_upperUnipotent_iff _).mpr
    constructor
    · intro i j hij
      rw [firstBlockEmbedding_entry]
      split_ifs with hc
      · exact upperUnipotent_below ⟨g, hg⟩ _ _ hij
      · exact Matrix.one_apply_ne (ne_of_gt hij)
    · intro i
      rw [firstBlockEmbedding_entry]
      split_ifs with hc
      · exact upperUnipotent_diag ⟨g, hg⟩ _
      · exact Matrix.one_apply_eq _

/-- Embed the upper unipotent group in the initial diagonal block, with identity on the remaining
coordinates. -/
def unipotentFirstBlock (h : m ≤ n) : upperUnipotent (F := F) m →* upperUnipotent (F := F) n :=
  ((firstBlockEmbedding h).comp (upperUnipotent m).subtype).codRestrict _
    (fun u => (firstBlockEmbedding_mem_upperUnipotent_iff h u.val).mpr u.property)

theorem firstBlockEmbedding_mem_mirabolic (h : m ≤ n) (g : GeneralLinear m F) :
    firstBlockEmbedding (Nat.le_trans h (Nat.le_succ n)) g ∈ mirabolic n := by
  rw [firstBlockEmbedding_succ]
  exact (mirabolicSection (firstBlockEmbedding h g)).property

@[simp] theorem character_unipotentFirstBlock (h : m ≤ n)
    (ψ : AddChar F ℂ) (u : upperUnipotent (F := F) m) :
    character ψ (unipotentFirstBlock h u) = character ψ u := by
  induction n, h using Nat.le_induction with
  | base =>
    have he : unipotentFirstBlock le_rfl u = u := Subtype.ext (firstBlockEmbedding_self u.val)
    rw [he]
  | succ n hn ih =>
    have he : unipotentFirstBlock (Nat.le_trans hn (Nat.le_succ n)) u =
        unipotentSection (unipotentFirstBlock hn u) :=
      Subtype.ext (firstBlockEmbedding_succ hn u.val)
    rw [he, character_unipotentSection, ih]

end FiniteGeneralLinear.Whittaker
