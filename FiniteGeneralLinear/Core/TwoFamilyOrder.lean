module

public import Mathlib.Order.Sigma
public import Mathlib.Order.Hom.Set
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases

/-! # The order of two concatenated finite families

Increasing enumeration of a lexicographic family with two coarse labels
lists the entire first fiber and then the entire second fiber. This is
the ordering used when flattening two parabolic products.

## References

- Related ordered block indexing for parabolic induction:
Carmon2023, §2.2, Definition 2.9, and
  §2.3, Definition 2.16.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

/-- Flatten a position in one of two ordered families, placing the first family before the
second. -/
def twoFamilyIndex (l : Fin 2 → ℕ) (x : Σₗ i, Fin (l i)) : Fin (l 0 + l 1) :=
  Fin.cases
    (fun a : Fin (l 0) => Fin.castAdd (l 1) a)
    (Fin.cases (fun b : Fin (l 1) => Fin.natAdd (l 0) b) (fun i => Fin.elim0 i)) x.1 x.2

/-- Recover the family and position from an index in the concatenation of two families. -/
def twoFamilyLabel (l : Fin 2 → ℕ) (x : Fin (l 0 + l 1)) : Σₗ i, Fin (l i) :=
  Fin.addCases (m := l 0) (n := l 1)
    (fun a => (toLex ⟨0, a⟩ : Σₗ i, Fin (l i)))
    (fun b => (toLex ⟨1, b⟩ : Σₗ i, Fin (l i))) x

@[simp] theorem twoFamilyIndex_zero (l : Fin 2 → ℕ) (a : Fin (l 0)) :
    twoFamilyIndex l (toLex ⟨0, a⟩) = Fin.castAdd (l 1) a := rfl

@[simp] theorem twoFamilyIndex_one (l : Fin 2 → ℕ) (b : Fin (l 1)) :
    twoFamilyIndex l (toLex ⟨1, b⟩) = Fin.natAdd (l 0) b := rfl

@[simp] theorem twoFamilyLabel_castAdd (l : Fin 2 → ℕ) (a : Fin (l 0)) :
    twoFamilyLabel l (Fin.castAdd (l 1) a) = toLex ⟨0, a⟩ :=
  Fin.addCases_left a

@[simp] theorem twoFamilyLabel_natAdd (l : Fin 2 → ℕ) (b : Fin (l 1)) :
    twoFamilyLabel l (Fin.natAdd (l 0) b) = toLex ⟨1, b⟩ :=
  Fin.addCases_right b

/-- Equivalence between the dependent sum of two finite families and their concatenated index
set. -/
def twoFamilyFlatten (l : Fin 2 → ℕ) : (Σₗ i, Fin (l i)) ≃ Fin (l 0 + l 1) where
  toFun := twoFamilyIndex l
  invFun := twoFamilyLabel l
  left_inv := by
    rintro ⟨i, a⟩
    fin_cases i
    · change twoFamilyLabel l (twoFamilyIndex l (toLex ⟨0, a⟩)) = toLex ⟨0, a⟩
      rw [twoFamilyIndex_zero, twoFamilyLabel_castAdd]
    · change twoFamilyLabel l (twoFamilyIndex l (toLex ⟨1, a⟩)) = toLex ⟨1, a⟩
      rw [twoFamilyIndex_one, twoFamilyLabel_natAdd]
  right_inv x := by
    refine Fin.addCases (m := l 0) (n := l 1) (fun a => ?_) (fun b => ?_) x
    · rw [twoFamilyLabel_castAdd, twoFamilyIndex_zero]
    · rw [twoFamilyLabel_natAdd, twoFamilyIndex_one]

/-- Flatten two finite families while preserving their lexicographic order. -/
def twoFamilyOrderIso (l : Fin 2 → ℕ) : (Σₗ i, Fin (l i)) ≃o Fin (l 0 + l 1) where
  toEquiv := twoFamilyFlatten l
  map_rel_iff' := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    change (twoFamilyIndex l (toLex ⟨i, a⟩)).val ≤
      (twoFamilyIndex l (toLex ⟨j, b⟩)).val ↔
        Sigma.Lex (fun i j : Fin 2 => i < j)
          (fun i (a b : Fin (l i)) => a ≤ b) ⟨i, a⟩ ⟨j, b⟩
    rw [Sigma.lex_iff]
    fin_cases i <;> fin_cases j
    · simp
    · simp
      omega
    · simp
      omega
    · simp

theorem twoFamily_card (l : Fin 2 → ℕ) :
    Fintype.card (Σₗ i, Fin (l i)) = l 0 + l 1 := by
  change Fintype.card (Σ i, Fin (l i)) = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, Fin.sum_univ_two]

theorem twoFamilyEnumeration_eq (l : Fin 2 → ℕ) :
    Fintype.orderIsoFinOfCardEq (Σₗ i, Fin (l i)) rfl =
      (Fin.castOrderIso (twoFamily_card l)).trans (twoFamilyOrderIso l).symm :=
  Subsingleton.elim _ _

theorem ofFn_twoFamilyEnumeration {C : Type*} (l : Fin 2 → ℕ)
    (f : (Σₗ i, Fin (l i)) → C) :
    List.ofFn (fun a => f (Fintype.orderIsoFinOfCardEq (Σₗ i, Fin (l i)) rfl a)) =
      List.ofFn (fun a : Fin (l 0) => f (toLex ⟨0, a⟩)) ++
        List.ofFn (fun b : Fin (l 1) => f (toLex ⟨1, b⟩)) := by
  rw [twoFamilyEnumeration_eq]
  change List.ofFn (fun a => f ((twoFamilyOrderIso l).symm (Fin.cast (twoFamily_card l) a))) = _
  have he := List.ofFn_congr (twoFamily_card l)
    (fun a => f ((twoFamilyOrderIso l).symm (Fin.cast (twoFamily_card l) a)))
  calc
    _ = List.ofFn (fun a => f ((twoFamilyOrderIso l).symm
        (Fin.cast (twoFamily_card l) (Fin.cast (twoFamily_card l).symm a)))) := he
    _ = List.ofFn (fun a => f ((twoFamilyOrderIso l).symm a)) := by
      apply congrArg List.ofFn
      funext a
      apply congrArg (fun b => f ((twoFamilyOrderIso l).symm b))
      exact Fin.ext rfl
    _ = _ := by
      have hh : (fun a => f ((twoFamilyOrderIso l).symm a)) =
          Fin.append (fun a => f (toLex ⟨0, a⟩)) (fun b => f (toLex ⟨1, b⟩)) := by
        funext a
        change f (twoFamilyLabel l a) =
          Fin.append (fun a => f (toLex ⟨0, a⟩)) (fun b => f (toLex ⟨1, b⟩)) a
        refine Fin.addCases (m := l 0) (n := l 1) (fun i => ?_) (fun j => ?_) a <;>
          simp only [twoFamilyLabel_castAdd, twoFamilyLabel_natAdd,
            Fin.append_left, Fin.append_right]
      rw [hh, List.ofFn_fin_append]

end FiniteGeneralLinear
