module

public import FiniteGeneralLinear.ParabolicInduction.Bruhat.FerrersMatrices
public import Mathlib.Combinatorics.Hall.Finite

/-!
# Zero-one matrices with specified margins

The existence argument uses Hall's theorem. A row has one slot for each required
one; a column has one slot for each required zero. All slots are matched to
distinct cells. This also allows zero margins and arbitrary finite index types.

## References

- Carmon2023, Definitions 3.6–3.7, Theorem 3.8, Lemma 3.11 and
Theorem 3.12 (parameter matrices
  and Bruhat representatives); Math738Lectures, Chapter 4, section on parabolic induction.
-/

@[expose] public section

namespace FiniteGeneralLinear

open scoped BigOperators
open Finset

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Hall's condition for the row-slot/column-slot construction. -/
theorem binaryMargins_hall (r : α → ℕ) (c : β → ℕ)
    (hc : ∀ j, c j ≤ Fintype.card α)
    (hcut : ∀ I : Finset α, ∑ i ∈ I, r i ≤ ∑ j, min (c j) I.card) :
    ∃ f : (Σ i, Fin (r i)) ⊕ (Σ j, Fin (Fintype.card α - c j)) → α × β,
      Function.Injective f ∧
      (∀ x, (f (.inl x)).1 = x.1) ∧ (∀ y, (f (.inr y)).2 = y.1) := by
  classical
  let Slots := (Σ i, Fin (r i)) ⊕ (Σ j, Fin (Fintype.card α - c j))
  let t : Slots → Finset (α × β) := fun x =>
    match x with
    | .inl x => univ.filter (fun p => p.1 = x.1)
    | .inr y => univ.filter (fun p => p.2 = y.1)
  have hall (s : Finset Slots) : s.card ≤ (s.biUnion t).card := by
    let I := univ.filter (fun i => ∃ a : Fin (r i), Sum.inl ⟨i, a⟩ ∈ s)
    let J := univ.filter (fun j => ∃ b : Fin (Fintype.card α - c j), Sum.inr ⟨j, b⟩ ∈ s)
    have hs : s.card ≤ (∑ i ∈ I, r i) + ∑ j ∈ J, (Fintype.card α - c j) := by
      calc
        s.card ≤ ((I.sigma fun i => (univ : Finset (Fin (r i)))).disjSum
            (J.sigma fun j => (univ : Finset (Fin (Fintype.card α - c j))))).card := by
          apply card_le_card
          intro x hx
          cases x with
          | inl x =>
            apply Finset.inl_mem_disjSum.mpr
            exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, x.2, hx⟩, Finset.mem_univ _⟩
          | inr y =>
            apply Finset.inr_mem_disjSum.mpr
            exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, y.2, hx⟩, Finset.mem_univ _⟩
        _ = _ := by simp
    have hsub : (I ×ˢ univ) ∪ (Iᶜ ×ˢ J) ⊆ s.biUnion t := by
      rintro ⟨i, j⟩ hp
      rcases mem_union.mp hp with hp | hp
      · obtain ⟨a, ha⟩ := (mem_filter.mp (mem_product.mp hp).1).2
        exact mem_biUnion.mpr ⟨.inl ⟨i, a⟩, ha, by simp [t]⟩
      · obtain ⟨b, hb⟩ := (mem_filter.mp (mem_product.mp hp).2).2
        exact mem_biUnion.mpr ⟨.inr ⟨j, b⟩, hb, by simp [t]⟩
    have hdis : Disjoint (I ×ˢ (univ : Finset β)) (Iᶜ ×ˢ J) := by
      apply disjoint_left.mpr
      intro p hp hq
      exact (mem_compl.mp (mem_product.mp hq).1) (mem_product.mp hp).1
    have hnb : I.card * Fintype.card β + Iᶜ.card * J.card ≤ (s.biUnion t).card := by
      simpa [card_union_of_disjoint hdis] using card_le_card hsub
    have hcJ : (∑ j ∈ J, (Fintype.card α - c j)) + (∑ j ∈ J, c j) =
        J.card * Fintype.card α := by
      rw [← sum_add_distrib]
      simp_rw [Nat.sub_add_cancel (hc _)]
      simp
    have hcutJ : (∑ i ∈ I, r i) ≤ (∑ j ∈ J, c j) + I.card * Jᶜ.card := by
      calc
        (∑ i ∈ I, r i) ≤ ∑ j, min (c j) I.card := hcut I
        _ = (∑ j ∈ J, min (c j) I.card) + ∑ j ∈ Jᶜ, min (c j) I.card :=
          (sum_add_sum_compl J _).symm
        _ ≤ (∑ j ∈ J, c j) + ∑ _j ∈ Jᶜ, I.card := by
          apply Nat.add_le_add
          · exact sum_le_sum (fun _ _ => min_le_left _ _)
          · exact sum_le_sum (fun _ _ => min_le_right _ _)
        _ = _ := by simp [Nat.mul_comm]
    have hI := card_add_card_compl I
    have hJ := card_add_card_compl J
    nlinarith
  obtain ⟨f, hf, ht⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact ⟨f, hf, fun x => (mem_filter.mp (ht (.inl x))).2,
    fun y => (mem_filter.mp (ht (.inr y))).2⟩

/-- The subset inequalities characterize the possible margins of a zero-one
matrix. This is the existence direction, with no ordering assumptions.
-/
theorem exists_binaryMatrix (r : α → ℕ) (c : β → ℕ)
    (htotal : ∑ i, r i = ∑ j, c j)
    (hc : ∀ j, c j ≤ Fintype.card α)
    (hcut : ∀ I : Finset α, ∑ i ∈ I, r i ≤ ∑ j, min (c j) I.card) :
    ∃ A : α → β → ℕ, (∀ i j, A i j ≤ 1) ∧
      (∀ i, ∑ j, A i j = r i) ∧ (∀ j, ∑ i, A i j = c j) := by
  classical
  obtain ⟨f, hf, hrow, hcol⟩ := binaryMargins_hall r c hc hcut
  have hcard : Fintype.card ((Σ i, Fin (r i)) ⊕
      (Σ j, Fin (Fintype.card α - c j))) = Fintype.card (α × β) := by
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fintype.card_prod]
    rw [htotal, ← sum_add_distrib]
    simp_rw [Nat.add_sub_cancel' (hc _)]
    simp [Nat.mul_comm]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩)
  let A : α → β → ℕ := fun i j => if (e.symm (i, j)).isLeft then 1 else 0
  let B : α → β → ℕ := fun i j => if (e.symm (i, j)).isRight then 1 else 0
  have hA (x) : A (e x).1 (e x).2 = if x.isLeft then 1 else 0 := by
    simp only [A, Prod.mk.eta, Equiv.symm_apply_apply]
  have hB (x) : B (e x).1 (e x).2 = if x.isRight then 1 else 0 := by
    simp only [B, Prod.mk.eta, Equiv.symm_apply_apply]
  have hAr (i) : ∑ j, A i j = r i := by
    calc
      ∑ j, A i j = ∑ p : α × β, if p.1 = i then A p.1 p.2 else 0 := by
        simp [Fintype.sum_prod_type]
      _ = ∑ x, if (e x).1 = i then A (e x).1 (e x).2 else 0 :=
        (Equiv.sum_comp e _).symm
      _ = r i := by
        simp only [hA, Fintype.sum_sum_type, Fintype.sum_sigma]
        simp [e, hrow]
  have hBc (j) : ∑ i, B i j = Fintype.card α - c j := by
    calc
      ∑ i, B i j = ∑ p : α × β, if p.2 = j then B p.1 p.2 else 0 := by
        simp [Fintype.sum_prod_type]
      _ = ∑ x, if (e x).2 = j then B (e x).1 (e x).2 else 0 :=
        (Equiv.sum_comp e _).symm
      _ = Fintype.card α - c j := by
        simp only [hB, Fintype.sum_sum_type, Fintype.sum_sigma]
        simp [e, hcol]
  refine ⟨A, ?_, hAr, ?_⟩
  · intro i j
    dsimp [A]
    split_ifs <;> omega
  · intro j
    have hab (i) : A i j + B i j = 1 := by
      dsimp [A, B]
      cases e.symm (i, j) <;> rfl
    have hs : (∑ i, A i j) + (∑ i, B i j) = Fintype.card α := by
      rw [← sum_add_distrib]
      simp_rw [hab]
      simp
    rw [hBc] at hs
    have := hc j
    omega

/-- Among subsets of a fixed size, the initial segment has maximal sum in a
decreasing composition.
-/
theorem IsPartition.sum_subset_le_take {n : ℕ} {μ : Composition n} (hμ : IsPartition μ)
    (I : Finset (Fin μ.length)) :
    ∑ i ∈ I, μ.blocksFun i ≤ (μ.blocks.take I.card).sum := by
  classical
  have hlen : I.card ≤ μ.length := by simpa using I.card_le_univ
  let e := I.orderEmbOfFin rfl
  have he : ∀ k (hk : k < I.card), k ≤ (e ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk' : k < I.card := by omega
      have hp := ih hk'
      have ht := e.strictMono (show (⟨k, hk'⟩ : Fin I.card) < ⟨k + 1, hk⟩ from
        Nat.lt_succ_self k)
      change (e ⟨k, hk'⟩).val < (e ⟨k + 1, hk⟩).val at ht
      omega
  calc
    ∑ i ∈ I, μ.blocksFun i = ∑ k : Fin I.card, μ.blocksFun (e k) := by
      conv_lhs => rw [← I.image_orderEmbOfFin_univ rfl]
      exact sum_image (fun _ _ _ _ h => e.injective h)
    _ ≤ ∑ k : Fin I.card, μ.blocksFun (Fin.castLE hlen k) := by
      apply sum_le_sum
      intro k _
      exact hμ.antitone_get (he k.val k.isLt)
    _ = (μ.blocks.take I.card).sum := by
      rw [take_sum_eq_sum_blocksFun]
      apply sum_bij (fun k _ => Fin.castLE hlen k)
      · intro k _
        simp only [mem_filter, mem_univ, true_and, Fin.val_castLE]
        exact k.isLt
      · intro k _ l _ h
        exact Fin.castLE_injective hlen h
      · intro i hi
        exact ⟨⟨i.val, (mem_filter.mp hi).2⟩, mem_univ _, rfl⟩
      · intro k _
        rfl

namespace ParameterMatrix

variable {n : ℕ} {μ ν : Composition n}

/-- Existence in Theorem 3.8 for partitions. -/
theorem exists_zeroOne_of_dominates (hμ : IsPartition μ) (hν : IsPartition ν)
    (h : Dominates (conjugate ν) μ) :
    ∃ A : ParameterMatrix μ ν, A.IsZeroOne := by
  have hcut (I : Finset (Fin μ.length)) :
      ∑ i ∈ I, μ.blocksFun i ≤ ∑ j, min (ν.blocksFun j) I.card := by
    calc
      ∑ i ∈ I, μ.blocksFun i ≤ (μ.blocks.take I.card).sum := hμ.sum_subset_le_take I
      _ ≤ ((conjugate ν).blocks.take I.card).sum := by
        simpa only [sorted_eq hμ, sorted_eq (conjugate_isPartition ν)] using h I.card
      _ = _ := (sum_min_eq_conjugate_take hν I.card).symm
  have hc (j) : ν.blocksFun j ≤ Fintype.card (Fin μ.length) := by
    have hle := hcut univ
    simp only [μ.sum_blocksFun, card_univ] at hle
    have hsum : (∑ j, min (ν.blocksFun j) (Fintype.card (Fin μ.length))) =
        ∑ j, ν.blocksFun j := by
      apply le_antisymm
      · exact sum_le_sum (fun _ _ => min_le_left _ _)
      · simpa only [ν.sum_blocksFun] using hle
    have he := (sum_eq_sum_iff_of_le (fun j (_ : j ∈ univ) =>
      min_le_left (ν.blocksFun j) (Fintype.card (Fin μ.length)))).mp hsum j (mem_univ j)
    omega
  obtain ⟨A, hA, hr, hc'⟩ := exists_binaryMatrix μ.blocksFun ν.blocksFun
    (by rw [μ.sum_blocksFun, ν.sum_blocksFun]) hc hcut
  exact ⟨⟨A, hr, hc'⟩, hA⟩

/-- The Gale--Ryser existence criterion, in the notation of Theorem 3.8. -/
theorem exists_zeroOne_iff (hμ : IsPartition μ) (hν : IsPartition ν) :
    (∃ A : ParameterMatrix μ ν, A.IsZeroOne) ↔ Dominates (conjugate ν) μ :=
  ⟨fun ⟨_, hA⟩ => hA.conjugate_dominates hμ hν, exists_zeroOne_of_dominates hμ hν⟩

end ParameterMatrix

end FiniteGeneralLinear
