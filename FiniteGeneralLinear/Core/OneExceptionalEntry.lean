module

public import FiniteGeneralLinear.Core.TwoFamilyOrder

/-! # A finite word with one distinguished entry

The refined inducing word in Carmon's Lemma 5.4 has one retained
factor;
every other entry is the same cuspidal class.

## References

- Carmon2023, §5.2, Lemma 5.4 (restriction of
Speh and Steinberg representations).
-/

@[expose] public section

namespace FiniteGeneralLinear

/-- A list with one exceptional entry splits into two constant lists and that entry. -/
theorem ofFn_one_exception {C : Type*} (x : C) {n : ℕ} (f : Fin n → C) (j : Fin n)
    (h : ∀ i, i ≠ j → f i = x) :
    List.ofFn f = List.replicate j.val x ++ [f j] ++
      List.replicate (n - j.val - 1) x := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    revert h
    refine Fin.cases ?_ (fun j' => ?_) j
    · intro h
      have ht : (fun i : Fin n => f i.succ) = fun _ => x := by
        funext i
        exact h i.succ (Fin.succ_ne_zero i)
      simp [List.ofFn_succ, ht]
    · intro h
      have hzero : f 0 = x := h 0 (Fin.succ_ne_zero j').symm
      have htail : ∀ i : Fin n, i ≠ j' → f i.succ = x := by
        intro i hi
        exact h i.succ (fun he => hi (Fin.succ_inj.mp he))
      have hr := ih (fun i => f i.succ) j' htail
      simpa [List.ofFn_succ, hzero, Fin.val_succ, List.replicate_succ,
        Nat.add_sub_add_right] using congrArg (List.cons x) hr

end FiniteGeneralLinear
