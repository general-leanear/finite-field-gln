module

public import FiniteGeneralLinear.Modular.Determinant.ModularRankOneSupportComparison
public import FiniteGeneralLinear.Modular.CuspidalData.ModularCuspidalEmbedding

/-!
# Determinant blocks force rank-one cuspidal support

A nonzero map to parabolic induction with a positive-dimensional determinant
factor forces its rank-one character into the source's specified cuspidal
data. Embed the irreducible target factors in cuspidal inductions and use
induction in stages. The existing determinant-support calculation identifies
the rank-one label in that refinement; the Mackey support comparison traces
it back to the source data. This is the support contradiction in the
zero-form zeta multiplicity-one proof, in nondefining characteristic.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.ModularCuspidalData

variable {F k X : Type*} [Field F] [Finite F] [Field k] [IsAlgClosed k]
  [AddCommGroup X] [Module k X] {n : ℕ}
  (D : ModularCuspidalData F k n) (B : BlockDecomposition n)
  {V : Fin B.length → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, Module.Finite k (V i)]
  (ρ : ∀ i, Representation k (GeneralLinear (B.size i) F) (V i))
  [∀ i, Representation.IsIrreducible (ρ i)]

/-- Refine the irreducible target factors into cuspidal data. A positive
determinant block contributes its rank-one character, which any nonzero
intertwiner detects in the original source data. -/
theorem rankOne_mem_of_determinant_block_induction_hom
    (hq : (Nat.card F : k) ≠ 0) (j : Fin B.length) (hj : 0 < B.size j)
    (α : Fˣ →* kˣ)
    (e : (ρ j).Equiv (characterRepresentation (determinantCharacter α (B.size j))))
    (π : Representation k (GeneralLinear n F) X) (hπ : D.Embeds π)
    (T : π.IntertwiningMap (B.induction (externalTensorFamily ρ))) (hT : T ≠ 0) :
    modularRankOneCharacterClass α ∈ D.classes := by
  classical
  choose E hE using fun i => exists_modular_cuspidal_embedding hq (ρ i)
  have hdet : (E j).Embeds (characterRepresentation (determinantCharacter α (B.size j))) :=
    (IsSubrepresentation.of_equiv e.symm).trans (hE j)
  have hα : modularRankOneCharacterClass α ∈ (refine B E).classes := by
    rw [classes_refine, Multiset.mem_sum]
    exact ⟨j, Finset.mem_univ j, (E j).rankOne_mem_of_determinant_embedding α hdet hj⟩
  obtain ⟨I, hI⟩ := embeds_induction B E ρ hE
  have hIT : I.comp T ≠ 0 := by
    intro hz
    apply hT
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    apply hI
    exact (DFunLike.congr_fun hz x).trans (map_zero I).symm
  exact D.rankOne_mem_of_induced_hom (refine B E) α hq π hπ (I.comp T) hIT hα

/-- Excluding a rank-one character from the original cuspidal data kills
every map to an induction with its positive-dimensional determinant block. -/
theorem determinant_block_induction_hom_eq_zero
    (hq : (Nat.card F : k) ≠ 0) (j : Fin B.length) (hj : 0 < B.size j)
    (α : Fˣ →* kˣ) (hα : modularRankOneCharacterClass α ∉ D.classes)
    (e : (ρ j).Equiv (characterRepresentation (determinantCharacter α (B.size j))))
    (π : Representation k (GeneralLinear n F) X) (hπ : D.Embeds π)
    (T : π.IntertwiningMap (B.induction (externalTensorFamily ρ))) : T = 0 := by
  by_contra hT
  exact hα (D.rankOne_mem_of_determinant_block_induction_hom B ρ hq j hj α e π hπ T hT)

end FiniteGeneralLinear.ModularCuspidalData
