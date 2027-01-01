module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.TwoBlockComposition

/-! # Three consecutive blocks and their two parenthesizations

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.BlockDecomposition

variable {a b c N : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c = N)

/-- The positive composition `[a, b, c]`, transported to the specified ambient degree `N`. -/
abbrev threeComposition : Composition N where
  blocks := [a, b, c]
  blocks_pos := by simpa using And.intro ha (And.intro hb hc)
  blocks_sum := by simpa [Nat.add_assoc] using h

/-- Consecutive coordinates for the grouping `(a + b) + c` in the three-block associativity
calculation. -/
abbrev threeLeftCoordinates : Fin (a + b) ⊕ Fin c ≃ Fin N :=
  finSumFinEquiv.trans (finCongr h)

/-- Consecutive coordinates for the grouping `a + (b + c)` in the three-block associativity
calculation. -/
abbrev threeRightCoordinates : Fin a ⊕ Fin (b + c) ≃ Fin N :=
  finSumFinEquiv.trans (finCongr ((Nat.add_assoc a b c).symm.trans h))

theorem three_embedding_left_zero (i : Fin a) :
    (threeComposition ha hb hc h).embedding (0 : Fin 3) i =
      threeLeftCoordinates h (.inl (finSumFinEquiv (.inl i))) := by
  apply Fin.ext
  change 0 + i.val = i.val
  omega

theorem three_embedding_left_one (i : Fin b) :
    (threeComposition ha hb hc h).embedding (1 : Fin 3) i =
      threeLeftCoordinates h (.inl (finSumFinEquiv (.inr i))) := rfl

theorem three_embedding_left_two (i : Fin c) :
    (threeComposition ha hb hc h).embedding (2 : Fin 3) i =
      threeLeftCoordinates h (.inr i) := by
  apply Fin.ext
  change (a + b) + i.val = (a + b) + i.val
  rfl

theorem three_embedding_right_zero (i : Fin a) :
    (threeComposition ha hb hc h).embedding (0 : Fin 3) i =
      threeRightCoordinates h (.inl i) := by
  apply Fin.ext
  change 0 + i.val = i.val
  omega

theorem three_embedding_right_one (i : Fin b) :
    (threeComposition ha hb hc h).embedding (1 : Fin 3) i =
      threeRightCoordinates h (.inr (finSumFinEquiv (.inl i))) := rfl

theorem three_embedding_right_two (i : Fin c) :
    (threeComposition ha hb hc h).embedding (2 : Fin 3) i =
      threeRightCoordinates h (.inr (finSumFinEquiv (.inr i))) := by
  apply Fin.ext
  change (a + b) + i.val = a + (b + i.val)
  omega

variable {F : Type*} [Field F]

theorem three_parabolic_le_left :
    FiniteGeneralLinear.parabolic (F := F) (threeComposition ha hb hc h) ≤
      (two (threeLeftCoordinates h)).parabolic := by
  intro g hg
  apply (mem_two_parabolic _ _).mpr
  ext i j
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  cases j with
  | inl j =>
    change g.val (threeLeftCoordinates h (.inr i))
      (threeLeftCoordinates h (.inl (finSumFinEquiv (.inl j)))) = 0
    erw [← three_embedding_left_two ha hb hc h, ← three_embedding_left_zero ha hb hc h]
    exact hg (by erw [Composition.index_embedding, Composition.index_embedding]; norm_num)
  | inr j =>
    change g.val (threeLeftCoordinates h (.inr i))
      (threeLeftCoordinates h (.inl (finSumFinEquiv (.inr j)))) = 0
    erw [← three_embedding_left_two ha hb hc h, ← three_embedding_left_one ha hb hc h]
    exact hg (by erw [Composition.index_embedding, Composition.index_embedding]; norm_num)

theorem three_parabolic_le_right :
    FiniteGeneralLinear.parabolic (F := F) (threeComposition ha hb hc h) ≤
      (two (threeRightCoordinates h)).parabolic := by
  intro g hg
  apply (mem_two_parabolic _ _).mpr
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  cases i with
  | inl i =>
    change g.val (threeRightCoordinates h (.inr (finSumFinEquiv (.inl i))))
      (threeRightCoordinates h (.inl j)) = 0
    erw [← three_embedding_right_one ha hb hc h, ← three_embedding_right_zero ha hb hc h]
    exact hg (by erw [Composition.index_embedding, Composition.index_embedding]; norm_num)
  | inr i =>
    change g.val (threeRightCoordinates h (.inr (finSumFinEquiv (.inr i))))
      (threeRightCoordinates h (.inl j)) = 0
    erw [← three_embedding_right_two ha hb hc h, ← three_embedding_right_zero ha hb hc h]
    exact hg (by erw [Composition.index_embedding, Composition.index_embedding]; norm_num)

/-- Include the three-block parabolic in the coarser parabolic with block sizes `a + b` and `c`. -/
def threeLeftOuter :
    FiniteGeneralLinear.parabolic (F := F) (threeComposition ha hb hc h) →*
      (two (threeLeftCoordinates h)).parabolic (F := F) :=
  Subgroup.inclusion (three_parabolic_le_left ha hb hc h)

/-- Include the three-block parabolic in the coarser parabolic with block sizes `a` and `b + c`. -/
def threeRightOuter :
    FiniteGeneralLinear.parabolic (F := F) (threeComposition ha hb hc h) →*
      (two (threeRightCoordinates h)).parabolic (F := F) :=
  Subgroup.inclusion (three_parabolic_le_right ha hb hc h)

/-- Project the three-block parabolic onto the two-block parabolic inside its initial `a + b`
coordinates. -/
def threeLeftInner :
    FiniteGeneralLinear.parabolic (F := F) (threeComposition ha hb hc h) →*
      (two (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b))).parabolic (F := F) :=
  (((Pi.evalMonoidHom (fun i => GeneralLinear ((two (threeLeftCoordinates h)).size i) F) 0).comp
    (two (threeLeftCoordinates h)).projection).comp (threeLeftOuter ha hb hc h)).codRestrict _
    (fun p => by
      apply (mem_two_parabolic _ _).mpr
      ext i j
      change p.val.val (threeLeftCoordinates h (.inl (finSumFinEquiv (.inr i))))
        (threeLeftCoordinates h (.inl (finSumFinEquiv (.inl j)))) = 0
      erw [← three_embedding_left_one ha hb hc h, ← three_embedding_left_zero ha hb hc h]
      exact p.property (by
        erw [Composition.index_embedding, Composition.index_embedding]
        norm_num))

/-- Project the three-block parabolic onto the two-block parabolic inside its final `b + c`
coordinates. -/
def threeRightInner :
    FiniteGeneralLinear.parabolic (F := F) (threeComposition ha hb hc h) →*
      (two (finSumFinEquiv : Fin b ⊕ Fin c ≃ Fin (b + c))).parabolic (F := F) :=
  (((Pi.evalMonoidHom (fun i => GeneralLinear ((two (threeRightCoordinates h)).size i) F) 1).comp
    (two (threeRightCoordinates h)).projection).comp (threeRightOuter ha hb hc h)).codRestrict _
    (fun p => by
      apply (mem_two_parabolic _ _).mpr
      ext i j
      change p.val.val (threeRightCoordinates h (.inr (finSumFinEquiv (.inr i))))
        (threeRightCoordinates h (.inr (finSumFinEquiv (.inl j)))) = 0
      erw [← three_embedding_right_two ha hb hc h, ← three_embedding_right_one ha hb hc h]
      exact p.property (by
        erw [Composition.index_embedding, Composition.index_embedding]
        norm_num))

theorem threeLeftInner_projection
    (p : FiniteGeneralLinear.parabolic (F := F) (threeComposition ha hb hc h)) :
    twoLeviEquiv finSumFinEquiv ((two finSumFinEquiv).projection (threeLeftInner ha hb hc h p)) =
      (leviProjection (threeComposition ha hb hc h) p (0 : Fin 3),
        leviProjection (threeComposition ha hb hc h) p (1 : Fin 3)) := by
  apply Prod.ext <;> apply Units.ext <;> ext i j
  · change p.val.val (threeLeftCoordinates h (.inl (finSumFinEquiv (.inl i))))
        (threeLeftCoordinates h (.inl (finSumFinEquiv (.inl j)))) = _
    erw [← three_embedding_left_zero ha hb hc h, ← three_embedding_left_zero ha hb hc h]
    rfl
  · change p.val.val (threeLeftCoordinates h (.inl (finSumFinEquiv (.inr i))))
        (threeLeftCoordinates h (.inl (finSumFinEquiv (.inr j)))) = _
    erw [← three_embedding_left_one ha hb hc h, ← three_embedding_left_one ha hb hc h]
    rfl

theorem threeRightInner_projection
    (p : FiniteGeneralLinear.parabolic (F := F) (threeComposition ha hb hc h)) :
    twoLeviEquiv finSumFinEquiv ((two finSumFinEquiv).projection (threeRightInner ha hb hc h p)) =
      (leviProjection (threeComposition ha hb hc h) p (1 : Fin 3),
        leviProjection (threeComposition ha hb hc h) p (2 : Fin 3)) := by
  apply Prod.ext <;> apply Units.ext <;> ext i j
  · change p.val.val (threeRightCoordinates h (.inr (finSumFinEquiv (.inl i))))
        (threeRightCoordinates h (.inr (finSumFinEquiv (.inl j)))) = _
    erw [← three_embedding_right_one ha hb hc h, ← three_embedding_right_one ha hb hc h]
    rfl
  · change p.val.val (threeRightCoordinates h (.inr (finSumFinEquiv (.inr i))))
        (threeRightCoordinates h (.inr (finSumFinEquiv (.inr j)))) = _
    erw [← three_embedding_right_two ha hb hc h, ← three_embedding_right_two ha hb hc h]
    rfl

theorem threeLeftOuter_last
    (p : FiniteGeneralLinear.parabolic (F := F) (threeComposition ha hb hc h)) :
    (two (threeLeftCoordinates h)).projection (threeLeftOuter ha hb hc h p) 1 =
      leviProjection (threeComposition ha hb hc h) p (2 : Fin 3) := by
  apply Units.ext
  ext i j
  change p.val.val (threeLeftCoordinates h (.inr i)) (threeLeftCoordinates h (.inr j)) = _
  erw [← three_embedding_left_two ha hb hc h, ← three_embedding_left_two ha hb hc h]
  rfl

theorem threeRightOuter_first
    (p : FiniteGeneralLinear.parabolic (F := F) (threeComposition ha hb hc h)) :
    (two (threeRightCoordinates h)).projection (threeRightOuter ha hb hc h p) 0 =
      leviProjection (threeComposition ha hb hc h) p (0 : Fin 3) := by
  apply Units.ext
  ext i j
  change p.val.val (threeRightCoordinates h (.inl i)) (threeRightCoordinates h (.inl j)) = _
  erw [← three_embedding_right_zero ha hb hc h, ← three_embedding_right_zero ha hb hc h]
  rfl

end FiniteGeneralLinear.BlockDecomposition
