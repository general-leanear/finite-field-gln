module

public import FiniteGeneralLinear.ParabolicInduction.Support.SupportPartitions

/-!
# A symmetric table transferring a shared support element

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {I C : Type*} [DecidableEq I] [DecidableEq C]

/-- Move one common element from each of two diagonal entries to the two cross entries. -/
def supportCoupling (S : I → Multiset C) (a b : I) (c : C) (i j : I) : Multiset C :=
  if i = j then (if i = a ∨ i = b then (S i).erase c else S i)
  else if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then {c} else 0

theorem supportCoupling_symm (S : I → Multiset C) (a b : I) (c : C) (i j : I) :
    supportCoupling S a b c i j = supportCoupling S a b c j i := by
  by_cases hij : i = j
  · subst j; rfl
  · simp [supportCoupling, hij, Ne.symm hij, and_comm, or_comm]

theorem supportCoupling_cross (S : I → Multiset C) {a b : I} (hab : a ≠ b) (c : C) :
    supportCoupling S a b c a b = {c} := by simp [supportCoupling, hab]

theorem supportCoupling_offDiagonal_card (S : I → Multiset C) (a b : I) (c : C)
    {i j : I} (hij : i ≠ j) : (supportCoupling S a b c i j).card ≤ 1 := by
  rw [supportCoupling, ite_eq_right hij]
  split_ifs <;> simp

/-- The symmetric transfer leaves every row sum unchanged. -/
theorem supportCoupling_row_sum [Fintype I] (S : I → Multiset C) {a b : I} (hab : a ≠ b) (c : C)
    (ha : c ∈ S a) (hb : c ∈ S b) (i : I) :
    ∑ j, supportCoupling S a b c i j = S i := by
  classical
  by_cases hia : i = a
  · subst i
    have h (j) : supportCoupling S a b c a j =
        (if j = a then (S a).erase c else 0) + (if j = b then {c} else 0) := by
      by_cases hja : j = a
      · subst j; simp [supportCoupling, hab]
      by_cases hjb : j = b
      · subst j; simp [supportCoupling, hab, hab.symm]
      simp [supportCoupling, hja, Ne.symm hja, hjb, hab]
    simp_rw [h]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left]
    exact Multiset.add_singleton_eq_iff.mpr ⟨ha, rfl⟩
  by_cases hib : i = b
  · subst i
    have h (j) : supportCoupling S a b c b j =
        (if j = b then (S b).erase c else 0) + (if j = a then {c} else 0) := by
      by_cases hjb : j = b
      · subst j; simp [supportCoupling, hab.symm]
      by_cases hja : j = a
      · subst j; simp [supportCoupling, hab, hab.symm]
      simp [supportCoupling, hja, hjb, Ne.symm hjb]
    simp_rw [h]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left]
    exact Multiset.add_singleton_eq_iff.mpr ⟨hb, rfl⟩
  · have h (j) : supportCoupling S a b c i j = if j = i then S i else 0 := by
      simp [supportCoupling, hia, hib, eq_comm]
    simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left]

end FiniteGeneralLinear
