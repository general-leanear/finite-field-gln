module

public import FiniteGeneralLinear.Core.PermutationLength

/-! # Adjacent transpositions and their braid relation

The two three-letter products on neighboring positions agree. The
intermediate permutations have ascents at the indicated position, which
allows an algebra with increasing-length multiplication to inherit the braid.

## References

- Carmon2023, §5.3, Theorem 5.22 and the type-A
Hecke relations.
-/

@[expose] public section

namespace FiniteGeneralLinear.Permutation
variable {n : ℕ}

/-- Neighboring adjacent transpositions satisfy the braid relation. -/
theorem adjacent_braid (i : Fin n) :
    adjacent i.castSucc * adjacent i.succ * adjacent i.castSucc =
      adjacent i.succ * adjacent i.castSucc * adjacent i.succ := by
  have hmid : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
  have hab : i.castSucc.castSucc ≠ i.succ.castSucc := by
    intro h
    have hv := congrArg Fin.val h
    change i.val = i.val + 1 at hv
    omega
  have hac : i.castSucc.castSucc ≠ i.succ.succ := by
    intro h
    have hv := congrArg Fin.val h
    change i.val = i.val + 1 + 1 at hv
    omega
  have hbc : i.succ.castSucc ≠ i.succ.succ := by
    intro h
    have hv := congrArg Fin.val h
    change i.val + 1 = i.val + 1 + 1 at hv
    omega
  dsimp only [adjacent]
  rw [hmid]
  calc
    _ = Equiv.swap i.castSucc.castSucc i.succ.succ := by
      rw [Equiv.swap_comm i.castSucc.castSucc i.succ.castSucc,
        Equiv.swap_comm i.succ.castSucc i.succ.succ]
      exact Equiv.swap_mul_swap_mul_swap hbc.symm hac.symm
    _ = _ := by
      symm
      rw [Equiv.swap_mul_swap_mul_swap hab hac, Equiv.swap_comm]

private theorem neighbor_ne (i : Fin n) :
    i.castSucc.castSucc ≠ i.succ.castSucc ∧
      i.castSucc.castSucc ≠ i.succ.succ ∧ i.succ.castSucc ≠ i.succ.succ := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    change i.val = i.val + 1 at hv
    omega
  constructor
  · intro h
    have hv := congrArg Fin.val h
    change i.val = i.val + 1 + 1 at hv
    omega
  · intro h
    have hv := congrArg Fin.val h
    change i.val + 1 = i.val + 1 + 1 at hv
    omega

theorem adjacent_neighbor_ascent (i : Fin n) :
    (adjacent i.succ).symm i.castSucc.castSucc <
      (adjacent i.succ).symm i.castSucc.succ := by
  obtain ⟨hab, hac, _⟩ := neighbor_ne i
  have hmid : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
  simp only [adjacent, Equiv.symm_swap, hmid,
    Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]
  change i.val < i.val + 1 + 1
  omega

theorem adjacent_neighbor_double_ascent (i : Fin n) :
    (adjacent i.succ * adjacent i.castSucc).symm i.castSucc.castSucc <
      (adjacent i.succ * adjacent i.castSucc).symm i.castSucc.succ := by
  obtain ⟨hab, hac, hbc⟩ := neighbor_ne i
  have hmid : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
  simp only [Equiv.Perm.mul_def, Equiv.symm_trans_apply, adjacent, Equiv.symm_swap, hmid,
    Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  change i.val + 1 < i.val + 1 + 1
  omega
theorem adjacent_neighbor_ascent_reverse (i : Fin n) :
    (adjacent i.castSucc).symm i.succ.castSucc <
      (adjacent i.castSucc).symm i.succ.succ := by
  obtain ⟨_, hac, hbc⟩ := neighbor_ne i
  have hmid : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
  simp only [adjacent, Equiv.symm_swap, hmid, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  change i.val < i.val + 1 + 1
  omega

theorem adjacent_neighbor_double_ascent_reverse (i : Fin n) :
    (adjacent i.castSucc * adjacent i.succ).symm i.succ.castSucc <
      (adjacent i.castSucc * adjacent i.succ).symm i.succ.succ := by
  obtain ⟨hab, hac, hbc⟩ := neighbor_ne i
  have hmid : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
  simp only [Equiv.Perm.mul_def, Equiv.symm_trans_apply, adjacent, Equiv.symm_swap, hmid,
    Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
    Equiv.swap_apply_of_ne_of_ne hab hac]
  change i.val < i.val + 1
  omega
/-- A nonidentity permutation first moves a position to a strictly larger position. -/
theorem exists_first_moved {c : ℕ} (w : Equiv.Perm (Fin c)) (hw : w ≠ 1) :
    ∃ a : Fin c, a < w a ∧ ∀ b : Fin c, b < a → w b = b := by
  classical
  let S := Finset.univ.filter (fun a : Fin c => w a ≠ a)
  have hS : S.Nonempty := by
    by_contra hn
    apply hw
    apply Equiv.ext
    intro a
    change w a = a
    by_contra ha
    exact hn ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  let a := S.min' hS
  have hne : w a ≠ a := (Finset.mem_filter.mp (S.min'_mem hS)).2
  have hfix (b : Fin c) (hb : b < a) : w b = b := by
    by_contra hn
    have hm : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hn⟩
    exact (not_le_of_gt hb) (S.min'_le b hm)
  refine ⟨a, ?_, hfix⟩
  by_contra hn
  have hle : w a ≤ a := le_of_not_gt hn
  rcases lt_or_eq_of_le hle with hl | he
  · have hh : w (w a) = w a := hfix (w a) hl
    exact hne (w.injective hh)
  · exact hne he

end FiniteGeneralLinear.Permutation
