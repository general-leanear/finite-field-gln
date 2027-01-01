module

public import FiniteGeneralLinear.ParabolicInduction.CuspidalData.CuspidalPowerData

/-!
# Grouping cuspidal inducing data by class
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F k : Type*} [Field F] [Finite F] [Field k] [CharZero k] [IsAlgClosed k] {n : ℕ}

-- Reindexing dependent block types unfolds their chosen coordinate equivalences.
/-- Group equal cuspidal classes into positive homogeneous blocks.

Reference: Carmon2023, Theorem 3.18, Proposition 3.22, Definition
3.23 and Corollaries 3.25–3.27
(cuspidal supports and homogeneous factorization); Math738Lectures, Chapter 4, section on cuspidal
representations.
-/
theorem CuspidalData.exists_homogeneous_grouping (D : CuspidalData F k n) :
    ∃ B : BlockDecomposition n, (∀ i, 0 < B.size i) ∧
      ∃ c : Fin B.length → GeneralLinearIrreducible F k, Function.Injective c ∧
        ∃ E : ∀ i, CuspidalData F k (B.size i),
          (∀ i χ, χ ∈ (E i).classes → χ = c i) ∧
          (CuspidalData.refine B E).classes = D.classes := by
  classical
  let S := D.classes
  let e := S.toFinset.equivFin.symm
  let c : Fin S.toFinset.card → GeneralLinearIrreducible F k := fun i => (e i).val
  have hmem (i) : c i ∈ S := Multiset.mem_toFinset.mp (e i).property
  let sz := fun i => S.count (c i) * (c i).1
  have hs : ∑ i, sz i = n := by
    calc
      ∑ i, sz i = ∑ χ : S.toFinset, S.count χ.val * χ.val.1 :=
        Equiv.sum_comp e (fun χ : S.toFinset => S.count χ.val * χ.val.1)
      _ = ∑ χ ∈ S.toFinset, S.count χ * χ.1 :=
        Finset.sum_coe_sort S.toFinset (fun χ => S.count χ * χ.1)
      _ = (S.map Sigma.fst).sum := by
        simpa only [nsmul_eq_mul, Nat.cast_id] using
          (Finset.sum_multiset_map_count S Sigma.fst).symm
      _ = n := D.classes_degree_sum
  let B : BlockDecomposition n :=
    { length := S.toFinset.card
      size := sz
      coordinates := Fintype.equivFinOfCardEq (by simpa using hs) }
  have hp (i) : 0 < B.size i :=
    Nat.mul_pos (Multiset.count_pos.mpr (hmem i)) (D.degree_pos_of_mem_classes (hmem i))
  let E : ∀ i, CuspidalData F k (B.size i) := fun i =>
    CuspidalData.power (c i) (D.degree_pos_of_mem_classes (hmem i))
      (D.isCuspidal_of_mem_classes (hmem i)) (S.count (c i))
  have hE (i) : (E i).classes = Multiset.replicate (S.count (c i)) (c i) :=
    CuspidalData.classes_power _ _ _ _
  refine ⟨B, hp, c, Subtype.val_injective.comp e.injective, E, ?_, ?_⟩
  · intro i χ hχ
    rw [hE] at hχ
    exact (Multiset.mem_replicate.mp hχ).2
  · rw [CuspidalData.classes_refine]
    simp_rw [hE, ← Multiset.nsmul_singleton]
    calc
      ∑ i, S.count (c i) • {c i} = ∑ χ : S.toFinset, S.count χ.val • {χ.val} :=
        Equiv.sum_comp e (fun χ : S.toFinset =>
          S.count χ.val • ({χ.val} : Multiset (GeneralLinearIrreducible F k)))
      _ = ∑ χ ∈ S.toFinset, S.count χ • {χ} :=
        Finset.sum_coe_sort S.toFinset (fun χ => S.count χ • ({χ} : Multiset _))
      _ = S := Multiset.toFinset_sum_count_nsmul_eq S

end FiniteGeneralLinear
