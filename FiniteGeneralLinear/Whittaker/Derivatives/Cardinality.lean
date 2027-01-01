module

public import FiniteGeneralLinear.Whittaker.Derivatives.MirabolicStructure
public import FiniteGeneralLinear.Whittaker.Derivatives.Mirabolic
public import FiniteGeneralLinear.FiniteGroup.Induction.InductionDimension
public import Mathlib.Data.Nat.Choose.Basic

/-! # Orders of the mirabolic and unipotent groups and the Whittaker dimension

## References

- Related mirabolic restriction and Whittaker dimension: Math738Lectures,
§“Bernstein–Zelevinsky
  derivatives,” Theorem 6.9; Roditty2010, §2.4, pp. 9–12.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F : Type*} [Field F] {n : ℕ}

theorem affineElement_mem_upperUnipotent (g : upperUnipotent (F := F) n) (x : Fin n → F) :
    affineElement g.val x ∈ upperUnipotent (n + 1) := by
  apply (mem_upperUnipotent_iff _).mpr
  constructor
  · intro i j hij
    revert hij
    refine Fin.lastCases ?_ (fun i => ?_) i
    · intro hj
      rw [affineElement_val, affineMatrix_last]
      exact Matrix.one_apply_ne (ne_of_gt hj)
    · intro hj
      revert hj
      refine Fin.lastCases ?_ (fun j => ?_) j
      · intro h
        have := i.isLt
        simp only [Fin.lt_def, Fin.val_last, Fin.val_castSucc] at h
        omega
      · intro h
        rw [affineElement_val, affineMatrix_corner]
        exact upperUnipotent_below g i j (by simpa using h)
  · intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp
    · simp

/-- Upper-unipotent matrices have independent corner and last-column coordinates. -/
def unipotentCornerEquiv : upperUnipotent (F := F) (n + 1) ≃
    upperUnipotent (F := F) n × (Fin n → F) where
  toFun u :=
    (⟨mirabolicQuotient ⟨u.val, upperUnipotent_le_mirabolic u.property⟩,
      (mem_upperUnipotent_iff _).mpr ⟨fun i j h =>
        upperUnipotent_below u i.castSucc j.castSucc (by simpa using h),
        fun i => upperUnipotent_diag u i.castSucc⟩⟩,
      fun i => u.val.val i.castSucc (Fin.last n))
  invFun z := ⟨affineElement z.1.val z.2, affineElement_mem_upperUnipotent z.1 z.2⟩
  left_inv u := by
    apply Subtype.ext
    apply Units.ext
    exact (mirabolic_matrix ⟨u.val, upperUnipotent_le_mirabolic u.property⟩).symm
  right_inv z := by
    apply Prod.ext
    · apply Subtype.ext
      apply Units.ext
      ext i j
      exact affineMatrix_corner _ _ i j
    · funext i
      exact affineMatrix_column _ _ i

theorem card_upperUnipotent (n : ℕ) :
    Nat.card (upperUnipotent (F := F) n) = Nat.card F ^ n.choose 2 := by
  induction n with
  | zero =>
    have : Subsingleton (upperUnipotent (F := F) 0) := by
      constructor
      intro a b
      apply Subtype.ext
      apply Units.ext
      ext i
      exact Fin.elim0 i
    let := this
    simp
  | succ n ih =>
    rw [Nat.card_congr (unipotentCornerEquiv (F := F) (n := n)), Nat.card_prod,
      Nat.card_fun, Nat.card_fin, ih, ← pow_add, Nat.choose_succ_succ]
    simp [add_comm]

theorem card_mirabolic (n : ℕ) :
    Nat.card (mirabolic (F := F) n) = Nat.card (GeneralLinear n F) * Nat.card F ^ n := by
  rw [← Nat.card_congr (splitKernelEquiv mirabolicQuotient mirabolicSection
    mirabolicQuotient_section), Nat.card_prod,
    ← Nat.card_congr (radicalEquiv (F := F) (n := n)).toEquiv]
  rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative (Fin n → F) ≃ (Fin n → F)),
    Nat.card_fun, Nat.card_fin]

/-- The dimension forced by an irreducible cuspidal mirabolic restriction. -/
theorem finrank_mirabolicGelfandGraev [Finite F] (ψ : AddChar F ℂ) :
    Module.finrank ℂ (InducedSpace (mirabolicUnipotent (F := F) (n := n))
      (characterRepresentation (mirabolicCharacter ψ))) =
      Nat.card (GeneralLinear n F) * Nat.card F ^ n / Nat.card F ^ (n + 1).choose 2 := by
  rw [finrank_induced, Module.finrank_self, mul_one, Subgroup.index_eq_card_div,
    card_mirabolic]
  congr 1
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
    (upperUnipotent_le_mirabolic (F := F) (n := n))).toEquiv, card_upperUnipotent]

end FiniteGeneralLinear.Whittaker
