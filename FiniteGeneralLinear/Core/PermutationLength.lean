module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Hom.Set
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Tactic

/-!
# Inversion length and adjacent transpositions

The Coxeter length of a finite permutation is its inversion count.
Left multiplication by an adjacent transposition changes only the pair
of positions carrying the two adjacent values.

## References

- Carmon2023, Proposition 5.19 and Remark 5.20.
-/

@[expose] public section

namespace FiniteGeneralLinear.Permutation

variable {n : ℕ}

/-- The increasing pairs whose images appear in reverse order. -/
def inversions (w : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ w p.2 < w p.1

@[simp] theorem mem_inversions (w : Equiv.Perm (Fin n)) (p : Fin n × Fin n) :
    p ∈ inversions w ↔ p.1 < p.2 ∧ w p.2 < w p.1 := by
  simp only [inversions, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The inversion length of a finite permutation. -/
def length (w : Equiv.Perm (Fin n)) : ℕ := (inversions w).card

@[simp] theorem length_one : length (1 : Equiv.Perm (Fin n)) = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have h := (mem_inversions 1 p).mp hp
  exact lt_asymm h.1 h.2

/-- Reverse the images of an inversion to obtain an inversion of the inverse. -/
theorem length_inv (w : Equiv.Perm (Fin n)) : length w⁻¹ = length w := by
  symm
  apply Finset.card_bij (fun p _ => (w p.2, w p.1))
  · intro p hp
    obtain ⟨hp, hw⟩ := (mem_inversions w p).mp hp
    apply (mem_inversions w⁻¹ _).mpr
    simpa only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] using And.intro hw hp
  · intro p hp q hq he
    exact Prod.ext (w.injective (congrArg Prod.snd he))
      (w.injective (congrArg Prod.fst he))
  · intro p hp
    obtain ⟨hp, hw⟩ := (mem_inversions w⁻¹ p).mp hp
    refine ⟨(w.symm p.2, w.symm p.1), ?_, ?_⟩
    · apply (mem_inversions w _).mpr
      simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using And.intro hw hp
    · simp only [Equiv.apply_symm_apply]

/-- Swap the two values at adjacent indices. -/
def adjacent (i : Fin n) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.swap i.castSucc i.succ

@[simp] theorem adjacent_mul_self (i : Fin n) : adjacent i * adjacent i = 1 :=
  Equiv.swap_mul_self _ _

/-- An adjacent swap reverses the order of its distinguished pair and
preserves every other strict comparison. -/
theorem adjacent_lt_iff (i : Fin n) (a b : Fin (n + 1)) :
    adjacent i a < adjacent i b ↔
      (a = i.succ ∧ b = i.castSucc) ∨
        (a < b ∧ ¬ (a = i.castSucc ∧ b = i.succ)) := by
  simp only [adjacent, Equiv.swap_apply_def]
  split_ifs <;> simp_all only [Fin.ext_iff, Fin.lt_def, Fin.val_castSucc, Fin.val_succ,
    true_and, false_and, and_true, and_false, false_or, or_false, true_or,
    not_true_eq_false, not_false_eq_true, iff_false, iff_true] <;> omega

/-- On an ascent, left multiplication inserts exactly the distinguished
pair of preimages into the inversion set. -/
theorem inversions_adjacent_mul_of_lt (i : Fin n) (w : Equiv.Perm (Fin (n + 1)))
    (h : w.symm i.castSucc < w.symm i.succ) :
    inversions (adjacent i * w) =
      insert (w.symm i.castSucc, w.symm i.succ) (inversions w) := by
  ext p
  simp only [mem_inversions, Equiv.Perm.mul_apply, adjacent_lt_iff, Finset.mem_insert]
  constructor
  · rintro ⟨hp, ⟨hsucc, hcast⟩ | ⟨hw, hnot⟩⟩
    · exact Or.inl (Prod.ext (w.eq_symm_apply.mpr hcast) (w.eq_symm_apply.mpr hsucc))
    · exact Or.inr ⟨hp, hw⟩
  · rintro (hp | ⟨hp, hw⟩)
    · subst p
      exact ⟨h, Or.inl ⟨w.apply_symm_apply _, w.apply_symm_apply _⟩⟩
    · refine ⟨hp, Or.inr ⟨hw, ?_⟩⟩
      rintro ⟨hcast, hsucc⟩
      have hp₂ := w.eq_symm_apply.mpr hcast
      have hp₁ := w.eq_symm_apply.mpr hsucc
      exact lt_asymm h (by simpa only [hp₁, hp₂] using hp)

theorem length_adjacent_mul_of_lt (i : Fin n) (w : Equiv.Perm (Fin (n + 1)))
    (h : w.symm i.castSucc < w.symm i.succ) :
    length (adjacent i * w) = length w + 1 := by
  unfold length
  rw [inversions_adjacent_mul_of_lt i w h, Finset.card_insert_of_notMem]
  intro hp
  have hh := (mem_inversions w _).mp hp |>.2
  simp only [Equiv.apply_symm_apply] at hh
  have hi : i.castSucc < i.succ := by
    change i.val < i.val + 1
    omega
  exact lt_asymm hi hh

@[simp] theorem length_adjacent (i : Fin n) : length (adjacent i) = 1 := by
  have h := length_adjacent_mul_of_lt i 1 Fin.castSucc_lt_succ
  simpa only [mul_one, length_one, zero_add] using h

theorem length_adjacent_mul_of_gt (i : Fin n) (w : Equiv.Perm (Fin (n + 1)))
    (h : w.symm i.succ < w.symm i.castSucc) :
    length (adjacent i * w) + 1 = length w := by
  have h' : (adjacent i * w).symm i.castSucc < (adjacent i * w).symm i.succ := by
    simpa [adjacent, Equiv.Perm.mul_def] using h
  have he := length_adjacent_mul_of_lt i (adjacent i * w) h'
  simpa only [← mul_assoc, adjacent_mul_self, one_mul] using he.symm

/-- The inversion count vanishes precisely at the identity permutation. -/
theorem length_eq_zero_iff (w : Equiv.Perm (Fin n)) : length w = 0 ↔ w = 1 := by
  constructor
  · intro hz
    have hempty : inversions w = ∅ := Finset.card_eq_zero.mp hz
    have hmono : StrictMono w := by
      intro a b hab
      have hne : w a ≠ w b := w.injective.ne (ne_of_lt hab)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt
      · have hin : (a, b) ∈ inversions w := (mem_inversions w _).mpr ⟨hab, hgt⟩
        simp only [hempty, Finset.notMem_empty] at hin
    apply Equiv.ext
    intro a
    exact congrFun hmono.eq_id a
  · rintro rfl
    exact length_one

/-- Every nonidentity permutation has two adjacent values whose preimages
occur in decreasing order. -/
theorem exists_adjacent_descent (w : Equiv.Perm (Fin (n + 1))) (hw : w ≠ 1) :
    ∃ i : Fin n, w.symm i.succ < w.symm i.castSucc := by
  by_contra hn
  push Not at hn
  have hmono : StrictMono w.symm := Fin.strictMono_iff_lt_succ.mpr fun i =>
    lt_of_le_of_ne (hn i) (w.symm.injective.ne (by
      exact ne_of_lt Fin.castSucc_lt_succ))
  have he : w.symm = Equiv.refl _ := by
    apply Equiv.ext
    exact congrFun hmono.eq_id
  apply hw
  apply Equiv.ext
  intro a
  have ha := congrArg (fun e : Equiv.Perm (Fin (n + 1)) => e (w a)) he
  simpa only [Equiv.symm_apply_apply, Equiv.refl_apply, Equiv.Perm.one_apply] using ha.symm

/-- Induction by adjoining a simple transposition at an ascent. Every step
adds one inversion, so the construction also produces a reduced word. -/
@[elab_as_elim]
theorem length_induction {P : Equiv.Perm (Fin (n + 1)) → Prop}
    (one : P 1)
    (step : ∀ (i : Fin n) (w : Equiv.Perm (Fin (n + 1))),
      w.symm i.castSucc < w.symm i.succ → P w → P (adjacent i * w))
    (w : Equiv.Perm (Fin (n + 1))) : P w := by
  induction hlen : length w using Nat.strong_induction_on generalizing w with
  | ind m ih =>
    by_cases hw : w = 1
    · simpa only [hw] using one
    · obtain ⟨i, hi⟩ := exists_adjacent_descent w hw
      have hdrop := length_adjacent_mul_of_gt i w hi
      have hascent : (adjacent i * w).symm i.castSucc <
          (adjacent i * w).symm i.succ := by
        simpa [adjacent, Equiv.Perm.mul_def] using hi
      have hp := ih (length (adjacent i * w)) (by omega) (adjacent i * w) rfl
      simpa only [← mul_assoc, adjacent_mul_self, one_mul] using step i _ hascent hp

end FiniteGeneralLinear.Permutation
