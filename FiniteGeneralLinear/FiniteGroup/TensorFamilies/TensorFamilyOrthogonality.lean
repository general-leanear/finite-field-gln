module

public import FiniteGeneralLinear.FiniteGroup.TensorFamilies.TensorFamilyFunctionals
public import FiniteGeneralLinear.FiniteGroup.Characters.MatrixCoefficientOrthogonality

/-! # Schur averaging in two positions of a tensor family

Products of dual functionals separate finite tensor products. Applying
Schur orthogonality in two selected positions turns their inverse-action
sum into the swap of those positions, with the other positions fixed.

## References

- Carmon2023, proof of Theorem 5.22, equation (5.8).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped TensorProduct

variable {K I : Type*} [Field K] [Fintype I] {V : I → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)]

/-- Product functionals separate finite-dimensional tensor families. -/
theorem tensorFamilyFunctional_ext {v w : ⨂[K] i, V i}
    (h : ∀ φ : ∀ i, Module.Dual K (V i),
      tensorFamilyFunctional φ v = tensorFamilyFunctional φ w) :
    v = w := by
  have he (t : ⨂[K] i, Module.Dual K (V i)) :
      PiTensorProduct.dualDistrib t v = PiTensorProduct.dualDistrib t w := by
    induction t using PiTensorProduct.induction_on with
    | smul_tprod r φ =>
      simpa only [tensorFamilyFunctional, map_smul, LinearMap.smul_apply] using
        congrArg (r • ·) (h φ)
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  by_contra hne
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero K (sub_ne_zero.mpr hne)
  obtain ⟨t, ht⟩ := (PiTensorProduct.dualDistribEquiv (R := K) (M := V)).surjective φ
  apply hφ
  rw [map_sub, ← ht]
  exact sub_eq_zero.mpr (he t)

variable [DecidableEq I]

/-- Extract two distinguished factors from a finite product. -/
private theorem prod_eq_pair_mul_prod_erase (f : I → K) (a b : I) (hne : a ≠ b) :
    (∏ i, f i) = f a * f b * ∏ i ∈ (Finset.univ.erase a).erase b, f i := by
  classical
  calc
    _ = f a * ∏ i ∈ Finset.univ.erase a, f i :=
      (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ a)).symm
    _ = f a * (f b * ∏ i ∈ (Finset.univ.erase a).erase b, f i) := by
      rw [Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩)]
    _ = _ := (mul_assoc ..).symm

section PairAverage

variable {G W : Type*} [Group G] [Fintype G]
  [AddCommGroup W] [Module K W] [Module.Finite K W] [CharZero K] [IsAlgClosed K]

/-- Put an element and its inverse in two selected positions. -/
def inversePairElement (a b : I) (g : G) (j : I) : G := by
  classical
  exact if j = a then g⁻¹ else if j = b then g else 1

omit [Fintype I] in
/-- The inverse-action sum on two tensor positions is the degree-normalized swap. -/
theorem sum_externalTensor_inversePair [Finite I] (ρ : Representation K G W)
    [Representation.IsIrreducible ρ] (a b : I) (hne : a ≠ b) :
    (∑ g : G, externalTensorFamily (fun _ : I => ρ) (inversePairElement a b g)) =
      ((Fintype.card G : K) / (Module.finrank K W : K)) •
        (PiTensorProduct.reindex K (fun _ : I => W) (Equiv.swap a b)).toLinearMap := by
  classical
  let := Fintype.ofFinite I
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  change (∑ g : G, PiTensorProduct.map (fun j : I => ρ (inversePairElement a b g j)))
      (PiTensorProduct.tprod K v) =
    (((Fintype.card G : K) / (Module.finrank K W : K)) •
      (PiTensorProduct.reindex K (fun _ : I => W) (Equiv.swap a b)).toLinearMap)
        (PiTensorProduct.tprod K v)
  simp only [LinearMap.sum_apply, PiTensorProduct.map_tprod, LinearMap.smul_apply,
    LinearEquiv.coe_toLinearMap, PiTensorProduct.reindex_tprod]
  apply tensorFamilyFunctional_ext
  intro φ
  simp only [map_sum, map_smul, tensorFamilyFunctional_tprod, smul_eq_mul]
  let rest : K := ∏ j ∈ (Finset.univ.erase a).erase b, φ j (v j)
  have heval (g : G) :
      (∏ j : I, φ j (ρ (inversePairElement a b g j) (v j))) =
        φ a (ρ g⁻¹ (v a)) * φ b (ρ g (v b)) * rest := by
    rw [prod_eq_pair_mul_prod_erase _ a b hne]
    have hrest : (∏ j ∈ (Finset.univ.erase a).erase b,
        φ j (ρ (inversePairElement a b g j) (v j))) = rest := by
      apply Finset.prod_congr rfl
      intro j hj
      obtain ⟨hjb, hj⟩ := Finset.mem_erase.mp hj
      obtain ⟨hja, _⟩ := Finset.mem_erase.mp hj
      simp only [inversePairElement, ite_eq_right hja, ite_eq_right hjb, map_one,
        one_apply_eq_self]
    rw [hrest]
    simp only [inversePairElement, ite_true, ite_eq_right hne.symm]
  have hswap : (∏ j : I, φ j (v ((Equiv.swap a b).symm j))) =
      φ a (v b) * φ b (v a) * rest := by
    rw [prod_eq_pair_mul_prod_erase _ a b hne]
    have hrest : (∏ j ∈ (Finset.univ.erase a).erase b,
        φ j (v ((Equiv.swap a b).symm j))) = rest := by
      apply Finset.prod_congr rfl
      intro j hj
      obtain ⟨hjb, hj⟩ := Finset.mem_erase.mp hj
      obtain ⟨hja, _⟩ := Finset.mem_erase.mp hj
      rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hja hjb]
    rw [hrest]
    simp only [Equiv.symm_swap]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
  simp_rw [heval]
  rw [hswap, ← Finset.sum_mul]
  have horth := matrixCoefficient_orthogonality ρ (φ b) (φ a) (v a) (v b)
  have hcomm : (∑ g : G, φ a (ρ g⁻¹ (v a)) * φ b (ρ g (v b))) =
      (Fintype.card G : K) / (Module.finrank K W : K) * φ b (v a) * φ a (v b) := by
    rw [← horth]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hcomm]
  ring

end PairAverage

end FiniteGeneralLinear
