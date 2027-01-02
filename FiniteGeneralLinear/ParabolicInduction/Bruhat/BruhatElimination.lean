module

public import FiniteGeneralLinear.ParabolicInduction.Bruhat.PermutationDoubleCosets
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Triangular Gaussian elimination

The elimination step in Bruhat decomposition uses the first nonzero entry in
the last row. Its choice ensures that both the row and column operations are
upper triangular in their original coordinates.

## References

- Carmon2023, Lemma 3.11 and Theorems 3.12 and 3.15 (Bruhat
decomposition and parabolic double
  cosets); Math738Lectures, Chapter 4, section on parabolic induction.
-/

@[expose] public section

namespace FiniteGeneralLinear.Bruhat

open Matrix
open scoped BigOperators

variable {F : Type*} [Field F]

/-- A matrix with precisely one nonzero entry in each row and column. -/
def IsMonomial {α β : Type*} (M : Matrix α β F) : Prop := by
  classical
  exact ∃ e : β ≃ α, ∃ d : β → F, (∀ j, d j ≠ 0) ∧
    ∀ i j, M i j = if i = e j then d j else 0

theorem IsMonomial.submatrix {α β γ δ : Type*} {M : Matrix α β F}
    (h : IsMonomial M) (er : γ ≃ α) (ec : δ ≃ β) :
    IsMonomial (M.submatrix er ec) := by
  classical
  obtain ⟨e, d, hd, hM⟩ := h
  refine ⟨(ec.trans e).trans er.symm, d ∘ ec, fun j => hd _, ?_⟩
  intro i j
  simpa [Matrix.submatrix_apply, Equiv.eq_symm_apply] using hM (er i) (ec j)

theorem IsMonomial.fromBlocks {α : Type*} {M : Matrix α α F} (h : IsMonomial M)
    {c : F} (hc : c ≠ 0) :
    IsMonomial (Matrix.fromBlocks M 0 0 (fun _ _ : Unit => c)) := by
  classical
  obtain ⟨e, d, hd, hM⟩ := h
  refine ⟨Equiv.sumCongr e (Equiv.refl Unit), Sum.elim d (fun _ => c), ?_, ?_⟩
  · intro j
    cases j with
    | inl j => exact hd j
    | inr j => exact hc
  · intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simpa [Matrix.fromBlocks] using hM i j
      | inr j => simp [Matrix.fromBlocks]
    | inr i =>
      cases j <;> simp [Matrix.fromBlocks]

/-- Put one distinguished coordinate last, preserving the order of all others. -/
def splitIndex {n : ℕ} (p : Fin (n + 1)) : (Fin n ⊕ Unit) ≃ Fin (n + 1) :=
  (Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv' p).symm

@[simp] theorem splitIndex_inl {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    splitIndex p (.inl i) = p.succAbove i := by simp [splitIndex]

@[simp] theorem splitIndex_inr {n : ℕ} (p : Fin (n + 1)) (i : Unit) :
    splitIndex p (.inr i) = p := by simp [splitIndex]

theorem splitIndex_last_inl {n : ℕ} (i : Fin n) :
    splitIndex (Fin.last n) (.inl i) = i.castSucc := by simp

/-- Products preserve triangularity with respect to an arbitrary block order. -/
theorem blockTriangular_list_prod {α ι : Type*} [Fintype α] [DecidableEq α]
    [LinearOrder ι] (b : α → ι) (L : List (Matrix α α F))
    (h : ∀ M ∈ L, M.BlockTriangular b) : L.prod.BlockTriangular b := by
  induction L with
  | nil => exact Matrix.blockTriangular_one
  | cons M L ih =>
    exact (h M (by simp)).mul (ih (fun N hN => h N (by simp [hN])))

theorem transvection_blockTriangular {α ι : Type*} [DecidableEq α] [LinearOrder ι]
    (b : α → ι) (i j : α) (c : F) (h : b i ≤ b j ∨ c = 0) :
    (Matrix.transvection i j c).BlockTriangular b := by
  rcases h with h | rfl
  · apply Matrix.blockTriangular_one.add
    intro a d had
    change Matrix.single i j c a d = 0
    apply Matrix.single_apply_of_ne
    rintro ⟨rfl, rfl⟩
    exact (not_lt_of_ge h) had
  · simpa using (Matrix.blockTriangular_one (b := b) (R := F))

/-- Upper triangular matrices extend by the identity at any deleted coordinate. -/
theorem fromBlocks_blockTriangular {n : ℕ} (p : Fin (n + 1))
    {M : Matrix (Fin n) (Fin n) F} (hM : M.IsUpperTriangular) :
    (Matrix.fromBlocks M 0 0 (1 : Matrix Unit Unit F)).BlockTriangular (splitIndex p) := by
  intro i j hij
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      exact hM ((Fin.strictMono_succAbove p).lt_iff_lt.mp (by simpa using hij))
    | inr j => rfl
  | inr i =>
    cases j with
    | inl j => rfl
    | inr j => simp at hij

theorem isUnit_transvection {α : Type*} [Fintype α] [DecidableEq α]
    (i j : α) (hij : i ≠ j) (c : F) : IsUnit (Matrix.transvection i j c) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transvection_of_ne _ _ hij]
  exact isUnit_one

theorem isUnit_list_prod {α : Type*} [Monoid α] (L : List α)
    (h : ∀ a ∈ L, IsUnit a) : IsUnit L.prod := by
  induction L with
  | nil => exact isUnit_one
  | cons a L ih => exact (h a (by simp)).mul (ih (fun b hb => h b (by simp [hb])))

theorem isUnit_pivot_col {n : ℕ} (M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) F) :
    IsUnit (Matrix.Pivot.listTransvecCol M).prod := by
  apply isUnit_list_prod
  intro N hN
  simp only [Matrix.Pivot.listTransvecCol, Matrix.Pivot.listTransvecStructCol,
    List.map_ofFn] at hN
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hN
  exact isUnit_transvection _ _ (by simp) _

theorem isUnit_pivot_row {n : ℕ} (M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) F) :
    IsUnit (Matrix.Pivot.listTransvecRow M).prod := by
  apply isUnit_list_prod
  intro N hN
  simp only [Matrix.Pivot.listTransvecRow, Matrix.Pivot.listTransvecStructRow,
    List.map_ofFn] at hN
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hN
  exact isUnit_transvection _ _ (by simp) _

/-- Row elimination is upper triangular because the pivot is in the last row. -/
theorem pivot_col_blockTriangular {n : ℕ}
    (M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) F) :
    (Matrix.Pivot.listTransvecCol M).prod.BlockTriangular (splitIndex (Fin.last n)) := by
  apply blockTriangular_list_prod
  intro N hN
  simp only [Matrix.Pivot.listTransvecCol, Matrix.Pivot.listTransvecStructCol,
    List.map_ofFn] at hN
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hN
  apply transvection_blockTriangular
  exact Or.inl (by simpa using Fin.le_last i.castSucc)

/-- Column elimination is upper triangular because earlier last-row entries vanish. -/
theorem pivot_row_blockTriangular {n : ℕ} (p : Fin (n + 1))
    (M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) F)
    (hM : ∀ i, p.succAbove i < p → M (.inr ()) (.inl i) = 0) :
    (Matrix.Pivot.listTransvecRow M).prod.BlockTriangular (splitIndex p) := by
  apply blockTriangular_list_prod
  intro N hN
  simp only [Matrix.Pivot.listTransvecRow, Matrix.Pivot.listTransvecStructRow,
    List.map_ofFn] at hN
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hN
  apply transvection_blockTriangular
  by_cases hi : p ≤ p.succAbove i
  · exact Or.inl (by simpa using hi)
  · exact Or.inr (by simp [hM i (lt_of_not_ge hi)])

/-- Triangular row and column operations reduce any invertible matrix to a
monomial matrix. The proof works over every field.
-/
theorem exists_triangular_monomial (n : ℕ) (M : Matrix (Fin n) (Fin n) F) (hM : IsUnit M) :
    ∃ L R : Matrix (Fin n) (Fin n) F,
      IsUnit L ∧ L.IsUpperTriangular ∧ IsUnit R ∧ R.IsUpperTriangular ∧
        IsMonomial (L * M * R) := by
  classical
  induction n with
  | zero =>
    refine ⟨1, 1, isUnit_one, Matrix.blockTriangular_one, isUnit_one,
      Matrix.blockTriangular_one, Equiv.refl _, fun _ => 1, fun _ => one_ne_zero, ?_⟩
    intro i
    exact Fin.elim0 i
  | succ n ih =>
    have hrow : ∃ j, M (Fin.last n) j ≠ 0 := by
      by_contra! hz
      exact ((Matrix.isUnit_iff_isUnit_det M).mp hM).ne_zero
        (Matrix.det_eq_zero_of_row_eq_zero (Fin.last n) hz)
    let s := Finset.univ.filter (fun j => M (Fin.last n) j ≠ 0)
    have hs : s.Nonempty := by simpa only [s, Finset.filter_nonempty_iff,
      Finset.mem_univ, true_and] using hrow
    let p := s.min' hs
    have hp : M (Fin.last n) p ≠ 0 := (Finset.mem_filter.mp (s.min'_mem hs)).2
    have hbefore (j : Fin (n + 1)) (hj : j < p) : M (Fin.last n) j = 0 := by
      by_contra hn
      have := s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
      exact (not_le_of_gt hj) this
    let er := splitIndex (Fin.last n)
    let ec := splitIndex p
    let M₀ := M.submatrix er ec
    have hM₀ : IsUnit M₀ := (Matrix.isUnit_submatrix_equiv er ec).mpr hM
    have hp₀ : M₀ (.inr ()) (.inr ()) ≠ 0 := by simpa [M₀, er, ec] using hp
    let Cₗ := (Matrix.Pivot.listTransvecCol M₀).prod
    let Cᵣ := (Matrix.Pivot.listTransvecRow M₀).prod
    let C := Cₗ * M₀ * Cᵣ
    have hC : IsUnit C := ((isUnit_pivot_col M₀).mul hM₀).mul (isUnit_pivot_row M₀)
    have hdiag : C.IsTwoBlockDiagonal :=
      Matrix.Pivot.isTwoBlockDiagonal_listTransvecCol_mul_mul_listTransvecRow M₀
        (isUnit_iff_ne_zero.mpr hp₀)
    have hCeq : C = Matrix.fromBlocks C.toBlocks₁₁ 0 0 C.toBlocks₂₂ := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks C, hdiag.1, hdiag.2]
    have hparts : IsUnit C.toBlocks₁₁ ∧ IsUnit C.toBlocks₂₂ := by
      rw [hCeq] at hC
      exact Matrix.isUnit_fromBlocks_zero₂₁.mp hC
    have hc : C (.inr ()) (.inr ()) ≠ 0 := by
      simpa [Matrix.det_unique, Matrix.toBlocks₂₂] using
        ((Matrix.isUnit_iff_isUnit_det _).mp hparts.2).ne_zero
    obtain ⟨L₁, R₁, hL₁, htL₁, hR₁, htR₁, hmono⟩ := ih C.toBlocks₁₁ hparts.1
    let L₂ := Matrix.fromBlocks L₁ 0 0 (1 : Matrix Unit Unit F)
    let R₂ := Matrix.fromBlocks R₁ 0 0 (1 : Matrix Unit Unit F)
    let L₀ := L₂ * Cₗ
    let R₀ := Cᵣ * R₂
    have hL₂ : IsUnit L₂ := Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hL₁, isUnit_one⟩
    have hR₂ : IsUnit R₂ := Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hR₁, isUnit_one⟩
    have hL₀ : IsUnit L₀ := hL₂.mul (isUnit_pivot_col M₀)
    have hR₀ : IsUnit R₀ := (isUnit_pivot_row M₀).mul hR₂
    have htL₀ : L₀.BlockTriangular er :=
      (fromBlocks_blockTriangular _ htL₁).mul (pivot_col_blockTriangular M₀)
    have htR₀ : R₀.BlockTriangular ec := by
      apply (pivot_row_blockTriangular p M₀ ?_).mul (fromBlocks_blockTriangular p htR₁)
      intro i hi
      simpa [M₀, er, ec] using hbefore (p.succAbove i) hi
    have hm₀ : IsMonomial (L₀ * M₀ * R₀) := by
      have he : L₀ * M₀ * R₀ =
          Matrix.fromBlocks (L₁ * C.toBlocks₁₁ * R₁) 0 0 C.toBlocks₂₂ := by
        calc
          L₀ * M₀ * R₀ = L₂ * C * R₂ := by simp only [L₀, R₀, C, Matrix.mul_assoc]
          _ = _ := by rw [hCeq]; simp [L₂, R₂, Matrix.fromBlocks_multiply]
      rw [he]
      have h22 : C.toBlocks₂₂ = fun _ _ : Unit => C (.inr ()) (.inr ()) := by
        ext i j
        cases i
        cases j
        rfl
      rw [h22]
      exact hmono.fromBlocks hc
    refine ⟨L₀.submatrix er.symm er.symm, R₀.submatrix ec.symm ec.symm,
      (Matrix.isUnit_submatrix_equiv er.symm er.symm).mpr hL₀, ?_,
      (Matrix.isUnit_submatrix_equiv ec.symm ec.symm).mpr hR₀, ?_, ?_⟩
    · intro i j hij
      exact htL₀ (by simpa using hij)
    · intro i j hij
      exact htR₀ (by simpa using hij)
    · have hrestore : M₀.submatrix er.symm ec.symm = M := by
        ext i j
        simp [M₀]
      have he : L₀.submatrix er.symm er.symm * M * R₀.submatrix ec.symm ec.symm =
          (L₀ * M₀ * R₀).submatrix er.symm ec.symm := by
        calc
          _ = L₀.submatrix er.symm er.symm * M₀.submatrix er.symm ec.symm *
              R₀.submatrix ec.symm ec.symm := by rw [hrestore]
          _ = _ := by rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
      rw [he]
      exact hm₀.submatrix er.symm ec.symm

/-- Every upper triangular matrix belongs to every standard parabolic. -/
theorem upper_mem_parabolic {n : ℕ} (μ : Composition n) (g : GeneralLinear n F)
    (hg : g.val.IsUpperTriangular) : g ∈ parabolic μ := by
  intro i j hij
  apply hg
  have h₁ := μ.lt_sizeUpTo_index_succ j
  have h₂ := μ.sizeUpTo_index_le i
  have h₃ := μ.monotone_sizeUpTo (show (μ.index j).val + 1 ≤ (μ.index i).val from hij)
  change j.val < μ.sizeUpTo ((μ.index j).val + 1) at h₁
  change j.val < i.val
  omega

/-- Every invertible matrix has a permutation representative under upper
triangular left and right operations, hence under any two standard parabolics.
-/
theorem exists_parabolic_permutation {n : ℕ} (μ ν : Composition n) (g : GeneralLinear n F) :
    ∃ w : Equiv.Perm (Fin n), g ∈ DoubleCoset.doubleCoset
      (permutationMatrix w) (parabolic (F := F) μ) (parabolic (F := F) ν) := by
  classical
  obtain ⟨L, R, hL, htL, hR, htR, hmono⟩ := exists_triangular_monomial n g.val g.isUnit
  obtain ⟨u, rfl⟩ := hL
  obtain ⟨v, rfl⟩ := hR
  obtain ⟨w, d, hd, he⟩ := hmono
  let D : GeneralLinear n F := Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal d)
    (by simpa [Matrix.det_diagonal] using Finset.prod_ne_zero_iff.mpr (fun j _ => hd j))
  have hfactor : u * g * v = permutationMatrix w * D := by
    apply Units.ext
    ext i j
    change (u.val * g.val * v.val) i j =
      ((permutationMatrix (F := F) w).val * Matrix.diagonal d) i j
    rw [he, Matrix.mul_diagonal]
    have hp : (permutationMatrix (F := F) w).val i j = if i = w j then 1 else 0 := by
      change w.symm.toPEquiv.toMatrix i j = _
      simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.symm_apply_eq]
    rw [hp]
    split_ifs <;> simp
  refine ⟨w, DoubleCoset.mem_doubleCoset.mpr ⟨u⁻¹,
    (parabolic μ).inv_mem (upper_mem_parabolic μ u htL), D * v⁻¹,
    (parabolic ν).mul_mem (upper_mem_parabolic ν D (Matrix.blockTriangular_diagonal d))
      ((parabolic ν).inv_mem (upper_mem_parabolic ν v htR)), ?_⟩⟩
  calc
    g = u⁻¹ * (u * g * v) * v⁻¹ := by group
    _ = u⁻¹ * permutationMatrix w * (D * v⁻¹) := by rw [hfactor]; group

end Bruhat

/-- Existence in Theorem 3.12: every parabolic double coset contains one of the
canonical parameter-matrix representatives.
-/
theorem exists_bruhat_representative {F : Type*} [Field F] {n : ℕ}
    (μ ν : Composition n) (g : GeneralLinear n F) :
    ∃ A : ParameterMatrix μ ν, g ∈ DoubleCoset.doubleCoset A.representative
      (parabolic (F := F) μ) (parabolic (F := F) ν) := by
  obtain ⟨w, hw⟩ := Bruhat.exists_parabolic_permutation μ ν g
  refine ⟨parameterOfPermutation μ ν w, ?_⟩
  have he := DoubleCoset.doubleCoset_eq_of_mem
    (permutationMatrix_mem_representative_doubleCoset (F := F) μ ν w)
  rwa [he] at hw

/-- The canonical representatives surject onto the parabolic double quotient. -/
theorem bruhat_representatives_surjective {F : Type*} [Field F] {n : ℕ}
    (μ ν : Composition n) : Function.Surjective
      (fun A : ParameterMatrix μ ν => DoubleCoset.mk
        (parabolic (F := F) μ) (parabolic (F := F) ν) A.representative) := by
  intro q
  obtain ⟨A, hA⟩ := exists_bruhat_representative μ ν q.out
  refine ⟨A, ?_⟩
  rw [← DoubleCoset.out_eq' q, DoubleCoset.eq]
  exact DoubleCoset.mem_doubleCoset.mp hA

end FiniteGeneralLinear
