module

public import FiniteGeneralLinear.Whittaker.Models.Bruhat
public import FiniteGeneralLinear.ParabolicInduction.Products.Basic
public import FiniteGeneralLinear.FiniteGroup.Induction.SingleCellEvaluation
public import Mathlib.Data.Fin.Tuple.Sort

/-! # The open Bruhat cell supporting parabolically induced Whittaker vectors

## References

- Math738Lectures, Theorem 6.10 and Corollary 6.12; Carmon2023,
§4.2.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F V : Type*} [Field F] {n : ℕ} [AddCommGroup V] [Module ℂ V]

theorem composition_index_monotone (μ : Composition n) : Monotone μ.index := by
  intro i j hij
  by_contra hn
  have hlt : (μ.index j).val + 1 ≤ (μ.index i).val := by
    have := not_le.mp hn
    change (μ.index j).val < (μ.index i).val at this
    omega
  have hsize := μ.monotone_sizeUpTo hlt
  have hi := μ.sizeUpTo_index_le i
  have hj := μ.lt_sizeUpTo_index_succ j
  simp only [Fin.val_succ] at hj
  change i.val ≤ j.val at hij
  omega

theorem upperUnipotent_le_parabolic (μ : Composition n) :
    upperUnipotent (F := F) n ≤ parabolic μ := by
  intro u hu i j hij
  exact upperUnipotent_below ⟨u, hu⟩ i j (by
    by_contra hn
    exact (not_le_of_gt hij) (composition_index_monotone μ (not_lt.mp hn)))

theorem diagonalUnit_mem_parabolic (μ : Composition n) (d : Fin n → Fˣ) :
    diagonalUnit d ∈ parabolic μ := by
  intro i j hij
  have hn : i ≠ j := by rintro rfl; exact (lt_irrefl _ hij)
  exact Matrix.diagonal_apply_ne _ hn

theorem parabolic_root_projection (μ : Composition n) (i j : Fin n)
    (hij : i < j) (hblock : μ.index i < μ.index j) (x : F) :
    leviProjection μ ⟨(rootElement i j hij x).val,
      upperUnipotent_le_parabolic μ (rootElement i j hij x).property⟩ = 1 := by
  funext t
  apply Units.ext
  ext a b
  change (Matrix.transvection i j x) (μ.embedding t a) (μ.embedding t b) =
    (1 : Matrix (Fin (μ.blocksFun t)) (Fin (μ.blocksFun t)) F) a b
  have hn : ¬ (i = μ.embedding t a ∧ j = μ.embedding t b) := by
    rintro ⟨rfl, rfl⟩
    simp only [μ.index_embedding, lt_self_iff_false] at hblock
  simp [Matrix.transvection, hn, Matrix.one_apply,
    (μ.embedding t).injective.eq_iff]

theorem monomial_leftDiagonal (w : Equiv.Perm (Fin n)) (d : Fin n → Fˣ) :
    monomial (F := F) w d = diagonalUnit (fun i => d (w.symm i)) * permutationMatrix w := by
  apply Units.ext
  ext i j
  change (monomial w d).val i j =
    ((Matrix.diagonal (fun i => (d (w.symm i) : F)) * (permutationMatrix w).val) :
      Matrix (Fin n) (Fin n) F) i j
  rw [Matrix.diagonal_mul, permutationMatrix_apply, monomial_entry]
  split_ifs with he
  · subst i; simp
  · simp

/-- An ascent between distinct Levi blocks forces the value of an eigenfunction to vanish. -/
theorem parabolic_supported_monomial_antitone (μ : Composition n)
    (σ : Representation ℂ (LeviGroup (F := F) μ) V) (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (f : jacquet (parabolicInduction μ σ) (upperUnipotent n) (character ψ))
    (w : Equiv.Perm (Fin n)) (d : Fin n → Fˣ) (hf : f.val.val (monomial w d) ≠ 0) :
    Antitone (μ.index ∘ w) := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    by_contra hn
    have hblock : μ.index (w i.castSucc) < μ.index (w i.succ) := not_le.mp hn
    have hwi : w i.castSucc < w i.succ := by
      by_contra h
      exact (not_le_of_gt hblock) (composition_index_monotone μ (not_lt.mp h))
    obtain ⟨x, hx⟩ := AddChar.ne_one_iff.mp hψ
    let a := rootElement (w i.castSucc) (w i.succ) hwi
      ((d i.castSucc : F) * (d i.succ : F)⁻¹ * x)
    let b := rootElement i.castSucc i.succ (by simp) x
    let a' : parabolic (F := F) μ := ⟨a.val, upperUnipotent_le_parabolic μ a.property⟩
    have ha : inflate μ σ a' = 1 := by
      change σ (leviProjection μ a') = 1
      rw [parabolic_root_projection μ _ _ hwi hblock, σ.map_one]
    have hl := f.val.property a' (monomial w d)
    have hr := inducedEigen_bicovariant (inflate μ σ) (character ψ) f 1 b (monomial w d)
    have he := rootElement_monomial w d i.castSucc i.succ (by simp) hwi x
    change a.val * monomial w d = monomial w d * b.val at he
    change f.val.val (a.val * monomial w d) = inflate μ σ a' (f.val.val (monomial w d)) at hl
    rw [ha, Module.End.one_apply, he] at hl
    simp only [Subgroup.coe_one, one_mul, map_one, Module.End.one_apply] at hr
    have hc : (character ψ b : ℂ) = ψ x := by
      rw [character_val, simpleRootSum_rootElement]
      simp
    rw [hc] at hr
    have hz : (ψ x - 1) • f.val.val (monomial w d) = 0 := by
      rw [sub_smul, one_smul, ← hr, hl, sub_self]
    exact hx (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hf))

/-- A supported weighted permutation belongs to the open parabolic-unipotent cell. -/
theorem parabolic_supported_monomial_cell (μ : Composition n)
    (σ : Representation ℂ (LeviGroup (F := F) μ) V) (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (f : jacquet (parabolicInduction μ σ) (upperUnipotent n) (character ψ))
    (w : Equiv.Perm (Fin n)) (d : Fin n → Fˣ) (hf : f.val.val (monomial w d) ≠ 0) :
    monomial w d ∈ DoubleCoset.doubleCoset longWeyl
      (parabolic (F := F) μ : Set (GeneralLinear n F)) (upperUnipotent (F := F) n) := by
  have ha := parabolic_supported_monomial_antitone μ σ ψ hψ f w d hf
  have hr : Antitone (μ.index ∘ Fin.revPerm) :=
    (composition_index_monotone μ).comp_antitone (fun i j hij => Fin.rev_le_rev.mpr hij)
  have he := Tuple.unique_antitone ha hr
  have hp : w * Fin.revPerm ∈ blockPermutations μ := by
    intro i
    have hh := congrFun he i.rev
    simpa using hh
  let p := diagonalUnit (fun i => d (w.symm i)) * permutationMatrix (w * Fin.revPerm)
  have hp' : p ∈ parabolic μ := (parabolic μ).mul_mem
    (diagonalUnit_mem_parabolic μ _) (levi_le_parabolic μ (permutationMatrix_mem_levi hp))
  apply DoubleCoset.mem_doubleCoset.mpr
  refine ⟨p, hp', 1, (upperUnipotent n).one_mem, ?_⟩
  rw [mul_one, monomial_leftDiagonal]
  change _ = (diagonalUnit _ * permutationMatrix (w * Fin.revPerm)) * permutationMatrix Fin.revPerm
  rw [permutationMatrix.map_mul]
  change _ = (diagonalUnit _ * (permutationMatrix w * longWeyl)) * longWeyl
  simp only [mul_assoc, longWeyl_mul_self, mul_one]

/-- All parabolically induced Whittaker eigenfunctions are supported on the open cell. -/
theorem parabolic_whittaker_support (μ : Composition n)
    (σ : Representation ℂ (LeviGroup (F := F) μ) V) (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (f : jacquet (parabolicInduction μ σ) (upperUnipotent n) (character ψ))
    (g : GeneralLinear n F)
    (hg : g ∉ DoubleCoset.doubleCoset longWeyl
      (parabolic (F := F) μ : Set (GeneralLinear n F)) (upperUnipotent (F := F) n)) :
    f.val.val g = 0 := by
  by_contra hn
  obtain ⟨u, v, w, d, rfl⟩ := exists_unipotent_monomial g
  let u' : parabolic (F := F) μ := ⟨u.val, upperUnipotent_le_parabolic μ u.property⟩
  have hm : f.val.val (monomial w d) ≠ 0 := by
    intro he
    apply hn
    rw [inducedEigen_bicovariant (inflate μ σ) (character ψ) f u' v,
      he, map_zero, smul_zero]
  obtain ⟨p, hp, z, hz, he⟩ := DoubleCoset.mem_doubleCoset.mp
    (parabolic_supported_monomial_cell μ σ ψ hψ f w d hm)
  apply hg
  apply DoubleCoset.mem_doubleCoset.mpr
  refine ⟨u.val * p, (parabolic μ).mul_mem u'.property hp,
    z * v.val, (upperUnipotent n).mul_mem hz v.property, ?_⟩
  rw [he]
  group

/-- Evaluation on the open cell gives exactly its Levi compatibility conditions. -/
def parabolicWhittakerCellEquiv (μ : Composition n)
    (σ : Representation ℂ (LeviGroup (F := F) μ) V) (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) :
    vectors (parabolicInduction μ σ) ψ ≃ₗ[ℂ]
      characterCell (inflate μ σ) (character ψ) longWeyl :=
  (LinearEquiv.ofEq _ _ (vectors_eq_jacquet _ _)).trans
    (singleCellEvaluationEquiv (inflate μ σ) (character ψ) longWeyl
      (parabolic_whittaker_support μ σ ψ hψ))

end FiniteGeneralLinear.Whittaker
