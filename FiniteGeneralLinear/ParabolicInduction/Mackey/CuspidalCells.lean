module

public import FiniteGeneralLinear.ParabolicInduction.Mackey.TabularFormula
public import FiniteGeneralLinear.ParabolicInduction.Products.SingleBlock
public import FiniteGeneralLinear.ParabolicInduction.Mackey.MatchingMatrices
public import FiniteGeneralLinear.Modular.Jacquet.ModularCuspidalVanishing

/-!
# Cuspidal vanishing in the tabular formula

Only matching matrices contribute when all inducing factors are cuspidal.
In particular, products with different numbers of cuspidal factors are disjoint.

## References

- Carmon2023, Theorems 3.15 and 3.18 (tabular multiplicity and
cuspidal intertwiners);
  Math738Lectures, Chapter 4, sections on parabolic induction and cuspidal representations.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

namespace BlockDecomposition

variable {n : ℕ} (D : BlockDecomposition n)

theorem active_card_pos (hn : 0 < n) : 0 < D.active.card :=
  Finset.card_pos.mpr ⟨D.index ⟨0, hn⟩, D.index_mem_active _⟩

theorem active_card_eq_one_iff : D.active.card = 1 ↔ ∃! i, 0 < D.size i := by
  classical
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
    refine ⟨i, ?_, ?_⟩
    · apply (D.mem_active i).mp
      rw [hi]
      exact Finset.mem_singleton_self i
    · intro j hj
      have hj' := (D.mem_active j).mpr hj
      rwa [hi, Finset.mem_singleton] at hj'
  · rintro ⟨i, hi, hu⟩
    apply Finset.card_eq_one.mpr
    refine ⟨i, Finset.ext (fun j => ?_)⟩
    rw [D.mem_active, Finset.mem_singleton]
    exact ⟨hu j, fun h => h ▸ hi⟩

variable {F k V W : Type*} [Field F] [Finite F] [Field k] [CharZero k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- A cuspidal representation has no maps into an induction with two nonempty blocks. -/
theorem finrank_intertwining_induction_eq_zero
    (ρ : Representation k (GeneralLinear n F) V) (hρ : IsCuspidal ρ)
    (hD : 1 < D.active.card) (σ : Representation k (D.Levi (F := F)) W) :
    Module.finrank k (ρ.IntertwiningMap (D.induction σ)) = 0 := by
  have hq : (Nat.card F : k) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let : Subsingleton (ρ.IntertwiningMap (D.induction σ)) :=
    ⟨fun f g => (D.intertwiner_induction_eq_zero_of_isCuspidal hq ρ hρ hD σ f).trans
      (D.intertwiner_induction_eq_zero_of_isCuspidal hq ρ hρ hD σ g).symm⟩
  exact Module.finrank_eq_zero_of_subsingleton k _

end BlockDecomposition

namespace ParameterMatrix

variable {n : ℕ} {μ ν : Composition n}

/-- Nonmatching tables have a row or a column with at least two nonempty cells. -/
theorem exists_multiple_cells_of_not_matching (A : ParameterMatrix μ ν) (hA : ¬ A.IsMatching) :
    (∃ i, 1 < (A.rowDecomposition i).active.card) ∨
      (∃ j, 1 < (A.columnDecomposition j).active.card) := by
  by_contra h
  push Not at h
  apply hA
  constructor
  · intro i
    apply ((A.rowDecomposition i).active_card_eq_one_iff).mp
    have hpos := (A.rowDecomposition i).active_card_pos (μ.one_le_blocksFun i)
    have := h.1 i
    omega
  · intro j
    apply ((A.columnDecomposition j).active_card_eq_one_iff).mp
    have hpos := (A.columnDecomposition j).active_card_pos (ν.one_le_blocksFun j)
    have := h.2 j
    omega

variable {F k : Type*} [Field F] [Finite F] [Field k] [CharZero k] [IsAlgClosed k]
  {V : Fin μ.length → Type*} {W : Fin ν.length → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, Module.Finite k (V i)]
  [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)] [∀ j, Module.Finite k (W j)]

omit [IsAlgClosed k] [∀ i, Module.Finite k (V i)] [∀ j, Module.Finite k (W j)] in
/-- Every nonmatching summand in the tabular formula vanishes for cuspidal factors. -/
theorem cuspidal_tabular_summand_eq_zero (A : ParameterMatrix μ ν)
    (π : ∀ i, Representation k (GeneralLinear (μ.blocksFun i) F) (V i))
    (τ : ∀ j, Representation k (GeneralLinear (ν.blocksFun j) F) (W j))
    (hπ : ∀ i, IsCuspidal (π i)) (hτ : ∀ j, IsCuspidal (τ j)) (hA : ¬ A.IsMatching)
    (χ : ∀ i j, IrreducibleCharacter k (GeneralLinear (A i j) F)) :
    (∏ i, Module.finrank k ((π i).IntertwiningMap
      ((A.rowDecomposition i).induction
        (externalTensorFamily (fun j => (χ i j).representation))))) *
    (∏ j, Module.finrank k ((τ j).IntertwiningMap
      ((A.columnDecomposition j).induction
        (externalTensorFamily (fun i => (χ i j).representation))))) = 0 := by
  classical
  rcases A.exists_multiple_cells_of_not_matching hA with ⟨i, hi⟩ | ⟨j, hj⟩
  · have hz := (A.rowDecomposition i).finrank_intertwining_induction_eq_zero
      (π i) (hπ i) hi (externalTensorFamily (fun j => (χ i j).representation))
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, zero_mul]
  · have hz := (A.columnDecomposition j).finrank_intertwining_induction_eq_zero
      (τ j) (hτ j) hj (externalTensorFamily (fun i => (χ i j).representation))
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hz, mul_zero]

end ParameterMatrix

variable {F k : Type*} [Field F] [Finite F] [Field k] [CharZero k] [IsAlgClosed k]
  {n : ℕ} (μ ν : Composition n)
  {V : Fin μ.length → Type*} {W : Fin ν.length → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, Module.Finite k (V i)]
  [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)] [∀ j, Module.Finite k (W j)]

/-- The unequal-length case of Theorem 3.18, also for reducible cuspidal factors. -/
theorem finrank_cuspidal_products_eq_zero_of_length_ne
    (π : ∀ i, Representation k (GeneralLinear (μ.blocksFun i) F) (V i))
    (τ : ∀ j, Representation k (GeneralLinear (ν.blocksFun j) F) (W j))
    (hπ : ∀ i, IsCuspidal (π i)) (hτ : ∀ j, IsCuspidal (τ j))
    (hlen : μ.length ≠ ν.length) :
    Module.finrank k ((parabolicProduct μ π).IntertwiningMap (parabolicProduct ν τ)) = 0 := by
  rw [parabolic_tabular_multiplicity]
  apply Finset.sum_eq_zero
  intro A _
  apply Finset.sum_eq_zero
  intro χ _
  exact A.cuspidal_tabular_summand_eq_zero π τ hπ hτ (fun h => hlen h.length_eq) χ

end FiniteGeneralLinear
