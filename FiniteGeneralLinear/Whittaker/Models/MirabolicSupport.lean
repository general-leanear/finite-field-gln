module

public import FiniteGeneralLinear.Whittaker.Models.Bruhat
public import FiniteGeneralLinear.Core.LeviDecomposition

/-! # The restriction of bi-Whittaker functions to the mirabolic subgroup

## References

- Math738Lectures, Lemma 6.3.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F : Type*} [Field F] {n : ℕ}

/-- The upper unipotent subgroup lies in the mirabolic subgroup. -/
theorem upperUnipotent_le_mirabolic :
    upperUnipotent (F := F) (n + 1) ≤ mirabolic n := by
  intro g hg
  change g.val (Fin.last n) = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (Fin.last n)
  funext j
  by_cases hj : j = Fin.last n
  · subst j
    simpa using upperUnipotent_diag ⟨g, hg⟩ (Fin.last n)
  · have hlt : j < Fin.last n := lt_of_le_of_ne (Fin.le_last j) hj
    rw [upperUnipotent_below ⟨g, hg⟩ _ _ hlt]
    simp [Ne.symm hj]

/-- The only supported weighted permutation in the mirabolic is the identity. -/
theorem supported_monomial_mirabolic (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (f : GeneralLinear (n + 1) F → ℂ) (hf : IsBiCharacter (character ψ) f)
    (w : Equiv.Perm (Fin (n + 1))) (d : Fin (n + 1) → Fˣ)
    (hn : f (monomial w d) ≠ 0) (hm : monomial w d ∈ mirabolic n) : monomial w d = 1 := by
  have hlast := congrFun hm (Fin.last n)
  simp only [Matrix.one_apply_eq] at hlast
  rw [monomial_entry] at hlast
  have hwlast : w (Fin.last n) = Fin.last n := by
    by_contra h
    simp only [Ne.symm h, ite_false] at hlast
    exact zero_ne_one hlast
  have hdlast : d (Fin.last n) = 1 := by
    apply Units.ext
    simpa only [hwlast, ite_true, Units.val_one] using hlast
  have ha := supported_monomial_ascents ψ hψ f hf w d hn
  have hw : ConsecutiveAscents w := fun i j hij hwij => (ha i j hij hwij).1
  have hwi (i : Fin (n + 1)) : w i = i := by
    have he := consecutiveAscents_interval w hw i (Fin.last n) (Fin.le_last i)
      (by rw [hwlast]; exact Fin.le_last _) (Fin.last n) (Fin.le_last i) le_rfl
    rw [hwlast] at he
    apply Fin.ext
    omega
  have hzero : w.symm 0 = 0 := by apply w.injective; rw [w.apply_symm_apply, hwi]
  have hd (i : Fin (n + 1)) : d i = 1 := by
    have hd' := fun i j hij hwij => (ha i j hij hwij).2
    have he := consecutiveAscents_suffix_weight w hw d hd' i (by rw [hzero]; exact Fin.zero_le _)
    have he' := consecutiveAscents_suffix_weight w hw d hd' (Fin.last n) (Fin.le_last _)
    exact he.trans (he'.symm.trans hdlast)
  apply Units.ext
  ext i j
  simp [monomial_entry, hwi, hd, Matrix.one_apply]

/-- A bi-Whittaker function can be nonzero on the mirabolic only on `Uₙ`. -/
theorem biCharacter_mirabolic_support (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (f : GeneralLinear (n + 1) F → ℂ) (hf : IsBiCharacter (character ψ) f)
    (g : GeneralLinear (n + 1) F) (hg : g ∈ mirabolic n) (hn : f g ≠ 0) :
    g ∈ upperUnipotent (n + 1) := by
  obtain ⟨u, v, w, d, he⟩ := exists_unipotent_monomial g
  have hu := upperUnipotent_le_mirabolic u.property
  have hv := upperUnipotent_le_mirabolic v.property
  have hm : monomial w d ∈ mirabolic n := by
    have he' : monomial w d = u.val⁻¹ * g * v.val⁻¹ := by rw [he]; group
    rw [he']
    exact (mirabolic n).mul_mem ((mirabolic n).mul_mem ((mirabolic n).inv_mem hu) hg)
      ((mirabolic n).inv_mem hv)
  have hn' : f (monomial w d) ≠ 0 := by
    intro hz
    apply hn
    rw [he, hf u v, hz, mul_zero]
  have hm' := supported_monomial_mirabolic ψ hψ f hf w d hn' hm
  rw [he, hm', mul_one]
  exact (upperUnipotent (n + 1)).mul_mem u.property v.property

end FiniteGeneralLinear.Whittaker
