module

public import FiniteGeneralLinear.Whittaker.Classification.ParabolicSupport
public import FiniteGeneralLinear.Core.LeviDecomposition

/-! # Whittaker characters on Levi blocks

## References

- Math738Lectures, Theorem 6.10 and Corollary 6.12; Carmon2023,
§4.2.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F : Type*} [Field F] {n : ℕ}

theorem simpleRootSum_doubleSum (A : Matrix (Fin n) (Fin n) F) :
    simpleRootSum A = ∑ i, ∑ j, if i.val + 1 = j.val then A i j else 0 := by
  classical
  unfold simpleRootSum
  rw [← Finset.sum_subtype (Finset.univ.filter
    (fun p : Fin n × Fin n => p.1.val + 1 = p.2.val)) (fun _ => by simp)
      (fun p : Fin n × Fin n => A p.1 p.2)]
  rw [Finset.sum_filter, Fintype.sum_prod_type]

/-- Superdiagonal sums add across the consecutive Levi blocks. -/
theorem simpleRootSum_leviEmbedding (μ : Composition n) (d : LeviGroup (F := F) μ) :
    simpleRootSum (leviEmbedding μ d).val = ∑ i, simpleRootSum (d i).val := by
  classical
  rw [simpleRootSum_doubleSum, ← Equiv.sum_comp μ.blocksFinEquiv, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [simpleRootSum_doubleSum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Equiv.sum_comp μ.blocksFinEquiv, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro b _
    rw [leviEmbedding_apply_cell, Matrix.blockDiagonal'_apply_eq]
    have he : (μ.blocksFinEquiv ⟨i, a⟩).val + 1 = (μ.blocksFinEquiv ⟨i, b⟩).val ↔
        a.val + 1 = b.val := by
      change (μ.embedding i a).val + 1 = (μ.embedding i b).val ↔ _
      simp only [Composition.coe_embedding]
      omega
    simp only [he]
  · intro j _ hji
    apply Finset.sum_eq_zero
    intro b _
    rw [leviEmbedding_apply_cell, Matrix.blockDiagonal'_apply_ne _ _ _ hji.symm]
    simp
  · simp

theorem leviEmbedding_transpose (μ : Composition n) (d : LeviGroup (F := F) μ) :
    generalLinearTranspose (leviEmbedding μ d) =
      leviEmbedding μ (fun i => generalLinearTranspose (d i)) := by
  apply Units.ext
  ext x y
  obtain ⟨⟨i, a⟩, rfl⟩ := μ.blocksFinEquiv.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := μ.blocksFinEquiv.surjective y
  rw [generalLinearTranspose_val, Matrix.transpose_apply,
    leviEmbedding_apply_cell, leviEmbedding_apply_cell]
  by_cases hij : i = j
  · subst j
    rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq]
    rfl
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hij),
      Matrix.blockDiagonal'_apply_ne _ _ _ hij]

theorem longConjugate_entry (g : GeneralLinear n F) (i j : Fin n) :
    (longWeyl * g * longWeyl).val i j = g.val i.rev j.rev := by
  change ((longWeyl (F := F)).val * g.val * longWeyl.val :
    Matrix (Fin n) (Fin n) F) i j = _
  rw [longWeyl_conjugate]
  rfl

theorem simpleRootSum_longConjugate (g : GeneralLinear n F) :
    simpleRootSum (longWeyl * g * longWeyl).val =
      simpleRootSum (generalLinearTranspose g).val := by
  simpa only [reflection, generalLinearTranspose_twice] using
    simpleRootSum_reflection (generalLinearTranspose g)

/-- A product of upper-unipotent groups, one for each Levi block. -/
abbrev LeviUnipotent (μ : Composition n) := ∀ i, upperUnipotent (F := F) (μ.blocksFun i)

/-- Include the product of the block upper unipotent groups in the Levi group. -/
def leviUnipotentHom (μ : Composition n) : LeviUnipotent (F := F) μ →* LeviGroup (F := F) μ where
  toFun u i := (u i).val
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Reverse each individual block to get the opposite unipotent subgroup of the Levi. -/
def leviLowerUnipotentHom (μ : Composition n) :
    LeviUnipotent (F := F) μ →* LeviGroup (F := F) μ where
  toFun u i := longWeyl * (u i).val * longWeyl
  map_one' := by funext i; simp
  map_mul' u v := by
    funext i
    change longWeyl * ((u i).val * (v i).val) * longWeyl =
      (longWeyl * (u i).val * longWeyl) * (longWeyl * (v i).val * longWeyl)
    simp only [mul_assoc]
    rw [← mul_assoc longWeyl longWeyl, longWeyl_mul_self, one_mul]

/-- The product of the ordinary Whittaker characters on the unipotent groups of the Levi blocks. -/
def leviCharacter (μ : Composition n) (ψ : AddChar F ℂ) :
    Character ℂ (LeviUnipotent (F := F) μ) where
  toFun u := ∏ i, character ψ (u i)
  map_one' := by simp
  map_mul' u v := by simp [Finset.prod_mul_distrib]

theorem leviCharacter_val (μ : Composition n) (ψ : AddChar F ℂ)
    (u : LeviUnipotent (F := F) μ) :
    (leviCharacter μ ψ u : ℂ) = ψ (∑ i, simpleRootSum (u i).val.val) := by
  simp only [leviCharacter, MonoidHom.coe_mk, OneHom.coe_mk, Units.coe_prod, character_val]
  have hs (s : Finset (Fin μ.length)) :
      ∏ i ∈ s, ψ (simpleRootSum (u i).val.val) =
        ψ (∑ i ∈ s, simpleRootSum (u i).val.val) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [ha, ih, AddChar.map_add_eq_mul]
  exact hs Finset.univ

theorem leviLower_above (μ : Composition n) (u : LeviUnipotent (F := F) μ)
    (i j : Fin n) (hij : i < j) :
    (leviEmbedding μ (leviLowerUnipotentHom μ u)).val i j = 0 := by
  obtain ⟨⟨a, i⟩, rfl⟩ := μ.blocksFinEquiv.surjective i
  obtain ⟨⟨b, j⟩, rfl⟩ := μ.blocksFinEquiv.surjective j
  rw [leviEmbedding_apply_cell]
  by_cases hab : a = b
  · subst b
    rw [Matrix.blockDiagonal'_apply_eq]
    change (longWeyl * (u a).val * longWeyl).val i j = 0
    rw [longConjugate_entry]
    apply upperUnipotent_below
    apply Fin.rev_lt_rev.mpr
    exact (μ.embedding a).strictMono.lt_iff_lt.mp hij
  · exact Matrix.blockDiagonal'_apply_ne _ _ _ hab

theorem leviLower_diag (μ : Composition n) (u : LeviUnipotent (F := F) μ) (i : Fin n) :
    (leviEmbedding μ (leviLowerUnipotentHom μ u)).val i i = 1 := by
  obtain ⟨⟨a, i⟩, rfl⟩ := μ.blocksFinEquiv.surjective i
  rw [leviEmbedding_apply_cell, Matrix.blockDiagonal'_apply_eq]
  change (longWeyl * (u a).val * longWeyl).val i i = 1
  rw [longConjugate_entry, upperUnipotent_diag]

/-- The opposite Levi unipotent, conjugated into the ambient upper unipotent. -/
def leviOppositeToUnipotent (μ : Composition n) (u : LeviUnipotent (F := F) μ) :
    upperUnipotent (F := F) n :=
  ⟨longWeyl * leviEmbedding μ (leviLowerUnipotentHom μ u) * longWeyl,
    (mem_upperUnipotent_iff _).mpr ⟨fun i j hij => by
      rw [longConjugate_entry]
      exact leviLower_above μ u _ _ (Fin.rev_lt_rev.mpr hij),
      fun i => by rw [longConjugate_entry, leviLower_diag]⟩⟩

theorem character_leviOpposite (μ : Composition n) (ψ : AddChar F ℂ)
    (u : LeviUnipotent (F := F) μ) :
    character ψ (leviOppositeToUnipotent μ u) = leviCharacter μ ψ u := by
  apply Units.ext
  rw [character_val, leviCharacter_val]
  change ψ (simpleRootSum (longWeyl * leviEmbedding μ (leviLowerUnipotentHom μ u) *
    longWeyl).val) = _
  rw [simpleRootSum_longConjugate, leviEmbedding_transpose, simpleRootSum_leviEmbedding]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change simpleRootSum (generalLinearTranspose (longWeyl * (u i).val * longWeyl)).val = _
  rw [transpose_mul, transpose_mul, longWeyl_transpose]
  simpa only [reflection, mul_assoc] using simpleRootSum_reflection (u i).val

end FiniteGeneralLinear.Whittaker
