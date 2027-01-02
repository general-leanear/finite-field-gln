module

public import Mathlib.Data.Fin.Rev
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Tactic

/-!
# Permutations occurring in Whittaker support

A permutation whose ascents all have length one consists of consecutive
increasing intervals, in reverse order. The weighted version below gives
precisely the reflection symmetry used in the Gelfand--Graev argument.

## References

- Carmon2023, §3.12, Theorem 3.12 (Bruhat decomposition), and §4.1,
root subgroups;
  Math738Lectures, Lemma 6.3.
-/

@[expose] public section

namespace FiniteGeneralLinear.Whittaker

variable {n : ℕ}

/-- Every ascent between adjacent positions is a step of length one. -/
def ConsecutiveAscents (w : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i.val + 1 = j.val → w i < w j → (w i).val + 1 = (w j).val

/-- An increasing pair belongs to a single consecutive increasing interval. -/
theorem consecutiveAscents_interval (w : Equiv.Perm (Fin n)) (hw : ConsecutiveAscents w)
    (i j : Fin n) (hij : i ≤ j) (hwij : w i ≤ w j) :
    ∀ k : Fin n, i ≤ k → k ≤ j → (w k).val + i.val = (w i).val + k.val := by
  induction hj : j.val using Nat.strong_induction_on generalizing j with
  | ind t ih =>
    intro k hik hkj
    by_cases he : i = j
    · have : k = i := le_antisymm (he ▸ hkj) hik
      subst k
      omega
    have hlt : i.val < j.val := Fin.lt_def.mp (lt_of_le_of_ne hij he)
    let p : Fin n := ⟨j.val - 1, by omega⟩
    have hpj : p.val + 1 = j.val := by dsimp [p]; omega
    have hip : i ≤ p := by change i.val ≤ p.val; omega
    have hwi : (w i).val < (w j).val := by
      apply lt_of_le_of_ne hwij
      intro heq
      exact he (w.injective heq)
    have hpne : w p ≠ w j := fun h => by
      have := congrArg Fin.val (w.injective h)
      omega
    by_cases hp : w p < w j
    · have hs := hw p j hpj hp
      have hiwp : w i ≤ w p := by change (w i).val ≤ (w p).val; omega
      by_cases hkj' : k = j
      · subst k
        have hi := ih p.val (by omega) p hip hiwp rfl p hip le_rfl
        omega
      · have hkp : k ≤ p := by
          have := Fin.lt_def.mp (lt_of_le_of_ne hkj hkj')
          change k.val ≤ p.val
          omega
        exact ih p.val (by omega) p hip hiwp rfl k hik hkp
    · have hjp : (w j).val < (w p).val := by
        have : (w p).val ≠ (w j).val := fun heq => hpne (Fin.ext heq)
        simp only [Fin.lt_def] at hp
        omega
      have hiwp : w i ≤ w p := by change (w i).val ≤ (w p).val; omega
      have hi := ih p.val (by omega) p hip hiwp rfl p hip le_rfl
      let q : Fin n := ⟨i.val + ((w j).val - (w i).val), by omega⟩
      have hiq : i ≤ q := by change i.val ≤ q.val; dsimp [q]; omega
      have hqp : q ≤ p := by change q.val ≤ p.val; dsimp [q]; omega
      have hq := ih p.val (by omega) p hip hiwp rfl q hiq hqp
      have hqval : q.val = i.val + ((w j).val - (w i).val) := rfl
      have hqj : w q = w j := by apply Fin.ext; omega
      have heq := congrArg Fin.val (w.injective hqj)
      dsimp [q] at heq
      omega

/-- The final increasing interval begins at the preimage of zero. -/
theorem consecutiveAscents_suffix {n : ℕ} (w : Equiv.Perm (Fin (n + 1)))
    (hw : ConsecutiveAscents w) (i : Fin (n + 1)) (hi : w.symm 0 ≤ i) :
    (w i).val + (w.symm 0).val = i.val := by
  have h := consecutiveAscents_interval w hw (w.symm 0) i hi (by simp) i hi le_rfl
  simpa using h

/-- Weights constant on adjacent ascents are constant on the final interval. -/
theorem consecutiveAscents_suffix_weight {D : Type*} {n : ℕ}
    (w : Equiv.Perm (Fin (n + 1))) (hw : ConsecutiveAscents w) (d : Fin (n + 1) → D)
    (hd : ∀ i j : Fin (n + 1), i.val + 1 = j.val → w i < w j → d i = d j)
    (i : Fin (n + 1)) (hi : w.symm 0 ≤ i) : d i = d (w.symm 0) := by
  induction hival : i.val using Nat.strong_induction_on generalizing i with
  | ind t ih =>
    by_cases he : i = w.symm 0
    · rw [he]
    let j : Fin (n + 1) := ⟨i.val - 1, by omega⟩
    have hj : w.symm 0 ≤ j := by
      have hne : i.val ≠ (w.symm 0).val := fun h => he (Fin.ext h)
      change (w.symm 0).val ≤ j.val
      dsimp [j]
      change (w.symm 0).val ≤ i.val at hi
      omega
    have hs := consecutiveAscents_suffix w hw i hi
    have hs' := consecutiveAscents_suffix w hw j hj
    have hji : j.val + 1 = i.val := by
      have hne : i.val ≠ (w.symm 0).val := fun h => he (Fin.ext h)
      change (w.symm 0).val ≤ i.val at hi
      dsimp [j]
      omega
    have hwij : w j < w i := by change (w j).val < (w i).val; omega
    exact (hd j i hji hwij).symm.trans (ih j.val (by omega) j hj rfl)

/-- The monomial matrix with constant weights on ascending intervals is fixed
by transpose followed by reflection in the anti-diagonal.
-/
theorem consecutiveAscents_reflection {D : Type*} (w : Equiv.Perm (Fin n))
    (hw : ConsecutiveAscents w) (d : Fin n → D)
    (hd : ∀ i j : Fin n, i.val + 1 = j.val → w i < w j → d i = d j) :
    ∀ i : Fin n, w (w i).rev = i.rev ∧ d (w i).rev = d i := by
  induction n using Nat.strong_induction_on with | ind n ih =>
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    let p := (w.symm 0).val
    let q := n + 1 - p
    have hp : p < n + 1 := (w.symm 0).isLt
    have hqp : q + p = n + 1 := by dsimp [q]; omega
    have hprefix (i : Fin (n + 1)) (hi : i.val < p) : q ≤ (w i).val := by
      by_contra! hh
      let j : Fin (n + 1) := ⟨(w i).val + p, by dsimp [q] at hh; omega⟩
      have hj : w.symm 0 ≤ j := by change p ≤ j.val; dsimp [j]; omega
      have hs := consecutiveAscents_suffix w hw j hj
      have hjval : j.val = (w i).val + p := rfl
      have he : w j = w i := by apply Fin.ext; change (w j).val + p = j.val at hs; omega
      have he' := congrArg Fin.val (w.injective he)
      omega
    let emb (i : Fin p) : Fin (n + 1) := ⟨i.val, i.isLt.trans hp⟩
    let f (i : Fin p) : Fin p := ⟨(w (emb i)).val - q, by
      have hb := (w (emb i)).isLt
      have hi := i.isLt
      omega⟩
    have hf : Function.Injective f := by
      intro i j he
      have hi := hprefix (emb i) i.isLt
      have hj := hprefix (emb j) j.isLt
      have hh := congrArg Fin.val he
      change (w (emb i)).val - q = (w (emb j)).val - q at hh
      have hw' : w (emb i) = w (emb j) := by apply Fin.ext; omega
      exact Fin.ext (congrArg (fun x : Fin (n + 1) => x.val) (w.injective hw'))
    let w' : Equiv.Perm (Fin p) := Equiv.ofBijective f ⟨hf, (Finite.injective_iff_surjective).mp hf⟩
    have hwval (i : Fin p) : (w' i).val + q = (w (emb i)).val := by
      have hi := hprefix (emb i) i.isLt
      change (w (emb i)).val - q + q = (w (emb i)).val
      omega
    have hw' : ConsecutiveAscents w' := by
      intro i j hij hw'ij
      have hi := hwval i
      have hj := hwval j
      have hs := hw (emb i) (emb j) hij (by
        change (w (emb i)).val < (w (emb j)).val
        change (w' i).val < (w' j).val at hw'ij
        omega)
      omega
    have hd' : ∀ i j : Fin p, i.val + 1 = j.val → w' i < w' j → d (emb i) = d (emb j) := by
      intro i j hij hw'ij
      apply hd (emb i) (emb j) hij
      have hi := hwval i
      have hj := hwval j
      change (w' i).val < (w' j).val at hw'ij
      change (w (emb i)).val < (w (emb j)).val
      omega
    have hr := ih p hp w' hw' (fun i => d (emb i)) hd'
    intro i
    by_cases hi : i.val < p
    · let i' : Fin p := ⟨i.val, hi⟩
      have hei : emb i' = i := Fin.ext rfl
      have hv := hwval i'
      rw [hei] at hv
      have hj : emb (w' i').rev = (w i).rev := by
        apply Fin.ext
        change ((w' i').rev).val = ((w i).rev).val
        simp only [Fin.val_rev]
        omega
      have hr' := hr i'
      constructor
      · have hv' := hwval (w' i').rev
        rw [hr'.1, hj] at hv'
        apply Fin.ext
        simp only [Fin.val_rev] at hv' ⊢
        have hi'val : i'.val = i.val := rfl
        omega
      · simpa only [hj, hei] using hr'.2
    · have hi' : w.symm 0 ≤ i := by change p ≤ i.val; omega
      have hs := consecutiveAscents_suffix w hw i hi'
      change (w i).val + p = i.val at hs
      have hj : w.symm 0 ≤ (w i).rev := by
        change p ≤ ((w i).rev).val
        simp only [Fin.val_rev]
        have := i.isLt
        omega
      have hs' := consecutiveAscents_suffix w hw (w i).rev hj
      constructor
      · apply Fin.ext
        change (w (w i).rev).val + p = ((w i).rev).val at hs'
        simp only [Fin.val_rev] at hs' ⊢
        have := i.isLt
        omega
      · exact (consecutiveAscents_suffix_weight w hw d hd _ hj).trans
          (consecutiveAscents_suffix_weight w hw d hd _ hi').symm

end FiniteGeneralLinear.Whittaker
