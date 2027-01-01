module

public import FiniteGeneralLinear.ParabolicInduction.Bruhat.ParameterMatrices

/-!
# Recovering parameter matrices from permutations

The entry `A(w)ᵢⱼ` counts the ones in block `(i,j)` of a permutation matrix.
In particular `A(w_A) = A`, the identity asserted after Remark 3.10.

## References

- Carmon2023, Definitions 3.6–3.7, Theorem 3.8, Lemma 3.11 and
Theorem 3.12 (parameter matrices
  and Bruhat representatives); Math738Lectures, Chapter 4, section on parabolic induction.
-/

@[expose] public section

namespace FiniteGeneralLinear

open scoped BigOperators

variable {n : ℕ}

private theorem index_fiber_card (μ : Composition n) (w : Equiv.Perm (Fin n))
    (i : Fin μ.length) :
    (Finset.univ.filter (fun x => μ.index (w x) = i)).card = μ.blocksFun i := by
  let f : Fin (μ.blocksFun i) → {x : Fin n // μ.index (w x) = i} :=
    fun a => ⟨w.symm (μ.embedding i a), by simp [μ.index_embedding]⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      apply (μ.embedding i).injective
      apply w.symm.injective
      exact congrArg Subtype.val h
    · intro x
      have hx : w x.val ∈ Set.range (μ.embedding i) :=
        μ.mem_range_embedding_iff'.mpr x.property.symm
      obtain ⟨a, ha⟩ := hx
      refine ⟨a, Subtype.ext ?_⟩
      change w.symm (μ.embedding i a) = x.val
      simp [ha]
  simpa [Fintype.card_subtype] using (Fintype.card_congr (Equiv.ofBijective f hf)).symm

/-- The parameter matrix `A(w)` of a permutation, defined by counting entries. -/
def parameterOfPermutation (μ ν : Composition n) (w : Equiv.Perm (Fin n)) :
    ParameterMatrix μ ν where
  entries i j := (Finset.univ.filter (fun x => μ.index (w x) = i ∧ ν.index x = j)).card
  row_sum i := by
    have h := Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ.filter (fun x => μ.index (w x) = i)) Finset.univ ν.index
    simp only [Finset.filter_filter, Finset.mem_univ, and_true] at h
    exact h.trans (index_fiber_card μ w i)
  col_sum j := by
    have h := Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ.filter (fun x => ν.index x = j)) Finset.univ (fun x => μ.index (w x))
    simp only [Finset.filter_filter, Finset.mem_univ, and_true] at h
    simpa only [and_comm] using h.trans (index_fiber_card ν (Equiv.refl _) j)

namespace ParameterMatrix

variable {μ ν : Composition n}

/-- Each entry of `A(w_A)` counts exactly the internal coordinates of its cell. -/
theorem parameterOfPermutation_apply (A : ParameterMatrix μ ν)
    (i : Fin μ.length) (j : Fin ν.length) :
    parameterOfPermutation μ ν A.permutation i j = A i j := by
  let f : Fin (A i j) →
      {x : Fin n // μ.index (A.permutation x) = i ∧ ν.index x = j} :=
    fun a => ⟨A.columnEquiv ⟨i, j, a⟩, by simp⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      have hc : (⟨i, j, a⟩ : A.Cell) = ⟨i, j, b⟩ :=
        A.columnEquiv.injective (congrArg Subtype.val h)
      simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using hc
    · intro x
      obtain ⟨c, hc⟩ := A.columnEquiv.surjective x.val
      have hi : c.1 = i := by
        rw [← A.rowEquiv_index c, ← A.permutation_columnEquiv c, hc]
        exact x.property.1
      have hj : c.2.1 = j := by
        rw [← A.columnEquiv_index c, hc]
        exact x.property.2
      rcases c with ⟨i', j', a⟩
      dsimp at hi hj
      subst i'
      subst j'
      exact ⟨a, Subtype.ext hc⟩
  have hcard := (Fintype.card_congr (Equiv.ofBijective f hf)).symm
  simpa [parameterOfPermutation, Fintype.card_subtype] using hcard

/-- The round-trip identity following Remark 3.10. -/
@[simp]
theorem parameterOfPermutation_permutation (A : ParameterMatrix μ ν) :
    parameterOfPermutation μ ν A.permutation = A := by
  ext i j
  exact A.parameterOfPermutation_apply i j

theorem permutation_injective :
    Function.Injective (permutation : ParameterMatrix μ ν → Equiv.Perm (Fin n)) := by
  intro A B h
  have := congrArg (parameterOfPermutation μ ν) h
  simpa using this

end ParameterMatrix

end FiniteGeneralLinear
