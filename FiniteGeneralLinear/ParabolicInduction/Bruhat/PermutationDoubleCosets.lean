module

public import FiniteGeneralLinear.ParabolicInduction.Bruhat.PermutationParameters
public import FiniteGeneralLinear.ParabolicInduction.Blocks.BlockPermutations
public import Mathlib.GroupTheory.DoubleCoset

/-!
# Double cosets of block-preserving permutations

The symmetric-group part of Theorem 3.12: parameter matrices classify double
cosets of Young subgroups, and each permutation matrix is parabolically
equivalent to its canonical representative. Gaussian elimination is a separate
step needed to extend this statement to all invertible matrices.

## References

- Carmon2023, Definitions 3.6–3.7, Theorem 3.8, Lemma 3.11 and
Theorem 3.12 (parameter matrices
  and Bruhat representatives); Math738Lectures, Chapter 4, section on parabolic induction.
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {n : ℕ}

/-- Permutations preserving every block of a composition. -/
def blockPermutations (μ : Composition n) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {w | ∀ x, μ.index (w x) = μ.index x}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro w v hw hv x
    exact (hw (v x)).trans (hv x)
  inv_mem' := by
    intro w hw x
    simpa using (hw (w⁻¹ x)).symm

@[simp]
theorem mem_blockPermutations (μ : Composition n) (w : Equiv.Perm (Fin n)) :
    w ∈ blockPermutations μ ↔ ∀ x, μ.index (w x) = μ.index x := Iff.rfl

/-- The original coordinates of a permutation, enumerated by its parameter cells. -/
noncomputable def permutationFiberEquiv (μ ν : Composition n) (w : Equiv.Perm (Fin n))
    (i : Fin μ.length) (j : Fin ν.length) :
    Fin (parameterOfPermutation μ ν w i j) ≃
      {x : Fin n // μ.index (w x) = i ∧ ν.index x = j} :=
  (Fintype.equivFinOfCardEq (by simp [parameterOfPermutation, Fintype.card_subtype])).symm

/-- Enumerating the fibers recovers the entire set of matrix coordinates. -/
noncomputable def permutationCellEquiv (μ ν : Composition n) (w : Equiv.Perm (Fin n)) :
    (parameterOfPermutation μ ν w).Cell ≃ Fin n :=
  (Equiv.sigmaCongrRight (fun i => Equiv.sigmaCongrRight (fun j =>
    permutationFiberEquiv μ ν w i j))).trans
  { toFun := fun c => c.2.2.val
    invFun := fun x => ⟨μ.index (w x), ν.index x, ⟨x, rfl, rfl⟩⟩
    left_inv := by
      rintro ⟨i, j, x, hi, hj⟩
      dsimp
      subst i
      subst j
      rfl
    right_inv := fun _ => rfl }

theorem permutationCellEquiv_row (μ ν : Composition n) (w : Equiv.Perm (Fin n))
    (c : (parameterOfPermutation μ ν w).Cell) :
    μ.index (w (permutationCellEquiv μ ν w c)) = c.1 :=
  (permutationFiberEquiv μ ν w c.1 c.2.1 c.2.2).property.1

theorem permutationCellEquiv_column (μ ν : Composition n) (w : Equiv.Perm (Fin n))
    (c : (parameterOfPermutation μ ν w).Cell) :
    ν.index (permutationCellEquiv μ ν w c) = c.2.1 :=
  (permutationFiberEquiv μ ν w c.1 c.2.1 c.2.2).property.2

/-- Every permutation is equivalent to `w_A` under permutations inside its blocks.

Reference: Carmon2023, Chapter 3; Math738Lectures; Moshe2008, §4.1.
-/
theorem permutation_factorization (μ ν : Composition n) (w : Equiv.Perm (Fin n)) :
    ∃ u ∈ blockPermutations μ, ∃ v ∈ blockPermutations ν,
      w = u * (parameterOfPermutation μ ν w).permutation * v := by
  let A := parameterOfPermutation μ ν w
  let e := permutationCellEquiv μ ν w
  let u := A.rowEquiv.symm.trans (e.trans w)
  let v := e.symm.trans A.columnEquiv
  refine ⟨u, ?_, v, ?_, ?_⟩
  · intro x
    obtain ⟨c, rfl⟩ := A.rowEquiv.surjective x
    simp only [u, Equiv.trans_apply, Equiv.symm_apply_apply, A.rowEquiv_index]
    exact permutationCellEquiv_row μ ν w c
  · intro x
    obtain ⟨c, rfl⟩ := e.surjective x
    simp only [v, Equiv.trans_apply, Equiv.symm_apply_apply]
    exact (A.columnEquiv_index c).trans (permutationCellEquiv_column μ ν w c).symm
  · apply Equiv.ext
    intro x
    simp [u, v, A, ParameterMatrix.permutation]

/-- The parameter matrix is unchanged by block permutations on either side. -/
theorem parameterOfPermutation_mul_blocks (μ ν : Composition n)
    (w u v : Equiv.Perm (Fin n)) (hu : u ∈ blockPermutations μ)
    (hv : v ∈ blockPermutations ν) :
    parameterOfPermutation μ ν (u * w * v) = parameterOfPermutation μ ν w := by
  change ∀ x, μ.index (u x) = μ.index x at hu
  change ∀ x, ν.index (v x) = ν.index x at hv
  ext i j
  change (Finset.univ.filter (fun x => μ.index ((u * w * v) x) = i ∧ ν.index x = j)).card =
    (Finset.univ.filter (fun x => μ.index (w x) = i ∧ ν.index x = j)).card
  apply Finset.card_bij (fun x _ => v x)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply, hu] at hx ⊢
    exact ⟨hx.1, (hv x).trans hx.2⟩
  · intro x _ y _ h
    exact v.injective h
  · intro y hy
    refine ⟨v.symm y, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply, hu,
      Equiv.apply_symm_apply] at hy ⊢
    refine ⟨hy.1, ?_⟩
    have h := hv (v.symm y)
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm.trans hy.2

/-- The symmetric-group double-coset criterion.

Reference: Carmon2023, Chapter 3; Math738Lectures; Moshe2008, §4.1.
-/
theorem permutation_doubleCoset_iff (μ ν : Composition n) (w w' : Equiv.Perm (Fin n)) :
    DoubleCoset.mk (blockPermutations μ) (blockPermutations ν) w =
        DoubleCoset.mk (blockPermutations μ) (blockPermutations ν) w' ↔
      parameterOfPermutation μ ν w = parameterOfPermutation μ ν w' := by
  constructor
  · rintro h
    obtain ⟨u, hu, v, hv, rfl⟩ := DoubleCoset.eq.mp h
    exact (parameterOfPermutation_mul_blocks μ ν w u v hu hv).symm
  · intro h
    obtain ⟨u, hu, v, hv, hw⟩ := permutation_factorization μ ν w
    obtain ⟨u', hu', v', hv', hw'⟩ := permutation_factorization μ ν w'
    apply DoubleCoset.eq.mpr
    refine ⟨u' * u⁻¹, (blockPermutations μ).mul_mem hu'
      ((blockPermutations μ).inv_mem hu), v⁻¹ * v',
      (blockPermutations ν).mul_mem ((blockPermutations ν).inv_mem hv) hv', ?_⟩
    rw [hw, hw', h]
    group

variable {F : Type*} [Field F]

/-- A block-preserving permutation matrix belongs to the Levi subgroup. -/
theorem permutationMatrix_mem_levi {μ : Composition n} {w : Equiv.Perm (Fin n)}
    (hw : w ∈ blockPermutations μ) : permutationMatrix (F := F) w ∈ levi μ := by
  apply (mem_levi μ _).mpr
  intro i j hij
  change w.symm.toPEquiv.toMatrix i j = 0
  have hne : w.symm i ≠ j := by
    intro he
    have hi : i = w j := by simpa using congrArg w he
    exact hij (hi ▸ hw j)
  simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hne]

/-- The existence step in Bruhat decomposition for permutation matrices.

Reference: Carmon2023, Chapter 3; Math738Lectures; Moshe2008, §4.1.
-/
theorem permutationMatrix_mem_representative_doubleCoset (μ ν : Composition n)
    (w : Equiv.Perm (Fin n)) :
    permutationMatrix (F := F) w ∈ DoubleCoset.doubleCoset
      (parameterOfPermutation μ ν w).representative
        (parabolic (F := F) μ) (parabolic (F := F) ν) := by
  obtain ⟨u, hu, v, hv, hw⟩ := permutation_factorization μ ν w
  apply DoubleCoset.mem_doubleCoset.mpr
  refine ⟨permutationMatrix u, levi_le_parabolic μ (permutationMatrix_mem_levi hu),
    permutationMatrix v, levi_le_parabolic ν (permutationMatrix_mem_levi hv), ?_⟩
  exact (congrArg (permutationMatrix (F := F)) hw).trans (by
    rw [map_mul, map_mul]
    rfl)

end FiniteGeneralLinear
