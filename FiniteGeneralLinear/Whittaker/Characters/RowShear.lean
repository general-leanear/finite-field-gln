module

public import FiniteGeneralLinear.LinearAlgebra.RowShear
public import FiniteGeneralLinear.Whittaker.Characters.UnipotentRecursion

/-! # The Whittaker character on a single upper row

## References

- Related row operation in the Bruhat support argument: Carmon2023,
§3.12, proof of Theorem 3.12;
  Math738Lectures, Lemma 6.3.
-/

@[expose] public section

namespace FiniteGeneralLinear.Whittaker

variable {F : Type*} [Field F] {n : ℕ}

theorem singleRow_mem_upperUnipotent (g : GeneralLinear (n + 1) F)
    (p : Fin (n + 1)) (a : Fin (n + 1) → F)
    (hg : g.val = 1 + rowMatrix p a) (ha : ∀ j, j ≤ p → a j = 0) :
    g ∈ upperUnipotent (n + 1) := by
  apply (mem_upperUnipotent_iff _).mpr
  constructor
  · intro i j hij
    rw [hg, Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hij), rowMatrix_apply, zero_add]
    split_ifs with hi
    · subst i
      exact ha j hij.le
    · rfl
  · intro i
    rw [hg, Matrix.add_apply, Matrix.one_apply_eq, rowMatrix_apply]
    by_cases hi : i = p
    · subst i
      simp [ha p le_rfl]
    · simp [hi]

theorem simpleRootSum_singleRow (p : Fin n) (a : Fin (n + 1) → F) :
    simpleRootSum (1 + rowMatrix p.castSucc a) = a p.succ := by
  classical
  rw [simpleRootSum_succ]
  have hi (i : Fin n) : i.castSucc ≠ i.succ := by
    intro h
    have he := congrArg Fin.val h
    change i.val = i.val + 1 at he
    omega
  simp [Matrix.add_apply, Matrix.one_apply_ne (hi _), rowMatrix, Fin.castSucc_inj]

theorem character_singleRow (ψ : AddChar F ℂ)
    (u : upperUnipotent (F := F) (n + 1)) (p : Fin n) (a : Fin (n + 1) → F)
    (hu : u.val.val = 1 + rowMatrix p.castSucc a) :
    (character ψ u : ℂ) = ψ (a p.succ) := by
  change ψ (simpleRootSum u.val.val) = _
  rw [hu, simpleRootSum_singleRow]

end FiniteGeneralLinear.Whittaker
