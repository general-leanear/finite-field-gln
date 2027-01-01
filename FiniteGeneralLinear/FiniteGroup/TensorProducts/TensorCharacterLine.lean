module

public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorCharacterSpaces
public import FiniteGeneralLinear.FiniteGroup.TensorFamilies.TensorFamilyFunctionals

/-! # The character line in a tensor product

The tensor of normalized character vectors spans the product character
space when each factor space is a line. The product functional gives
the scalar of every vector in that line.

## References

- Related tensor-product character lines: Carmon2023, §3.1,
Propositions 3.2–3.4; Theorem 3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped TensorProduct

variable {K I : Type*} [Field K] [CharZero K] [Fintype I]
  {G V : I → Type*} [∀ i, Group (G i)] [∀ i, Finite (G i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)]
  (ρ : ∀ i, Representation K (G i) (V i)) (χ : ∀ i, Character K (G i))

/-- Form a character eigenvector in an external tensor product from a family of character
eigenvectors. -/
def tensorFamilyCharacterVector (v : ∀ i, characterSpace (ρ i) (χ i)) :
    characterSpace (externalTensorFamily ρ) (piCharacter χ) :=
  ⟨PiTensorProduct.tprod K (fun i => (v i).val), by
    apply (mem_characterSpace _ _ _).mpr
    intro g
    change PiTensorProduct.map (fun i => ρ i (g i)) (PiTensorProduct.tprod K _) =
      (piCharacter χ g : K) • PiTensorProduct.tprod K _
    rw [PiTensorProduct.map_tprod]
    simp_rw [(fun i => (mem_characterSpace _ _ _).mp (v i).property (g i))]
    simp only [piCharacter, MonoidHom.coe_mk, OneHom.coe_mk, Units.coe_prod]
    exact (PiTensorProduct.tprod K).map_smul_univ _ _⟩

/-- A vector in a tensor product of character lines is determined by its value under the
normalized tensor functional. -/
theorem eq_smul_tensorFamilyCharacterVector
    (hd : ∀ i, Module.finrank K (characterSpace (ρ i) (χ i)) = 1)
    (φ : ∀ i, Module.Dual K (V i)) (v : ∀ i, characterSpace (ρ i) (χ i))
    (hv : ∀ i, φ i (v i).val = 1)
    (w : characterSpace (externalTensorFamily ρ) (piCharacter χ)) :
    w.val = tensorFamilyFunctional φ w.val • PiTensorProduct.tprod K (fun i => (v i).val) := by
  have hdim : Module.finrank K
      (characterSpace (externalTensorFamily ρ) (piCharacter χ)) = 1 := by
    rw [finrank_characterSpace_tensorFamily]
    simp only [hd, Finset.prod_const_one]
  let u := tensorFamilyCharacterVector ρ χ v
  have hu : tensorFamilyFunctional φ u.val = 1 := by
    change tensorFamilyFunctional φ (PiTensorProduct.tprod K _) = 1
    rw [tensorFamilyFunctional_tprod]
    simp only [hv, Finset.prod_const_one]
  have hnu : u ≠ 0 := by
    intro hz
    have hz' : u.val = 0 := congrArg Subtype.val hz
    rw [hz', map_zero] at hu
    exact zero_ne_one hu
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero' u hnu).mp hdim w
  have he : t = tensorFamilyFunctional φ w.val := by
    have he := congrArg (fun z => tensorFamilyFunctional φ z.val) ht
    change tensorFamilyFunctional φ (t • u.val) = tensorFamilyFunctional φ w.val at he
    simpa only [map_smul, hu, smul_eq_mul, mul_one] using he
  rw [he] at ht
  exact (congrArg Subtype.val ht).symm

end FiniteGeneralLinear
