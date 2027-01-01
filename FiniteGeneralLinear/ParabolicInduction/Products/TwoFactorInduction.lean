module

public import FiniteGeneralLinear.ParabolicInduction.Branching.CuspidalBranchingStep
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorMultiplicityExpansion
public import FiniteGeneralLinear.FiniteGroup.Representations.IntertwiningGroupEquiv
public import FiniteGeneralLinear.FiniteGroup.Induction.InductionProperties

/-! # Two-factor induction and its constituent expansion

Use the ordinary external tensor product for two arbitrary inducing
representations, on the actual positive two-block parabolic. Jacquet
adjunction and the semisimple decomposition of the first tensor factor
give the multiplicity calculation used in Carmon's Lemma 5.3.

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open CuspidalBranching

variable {F : Type*} [Field F] {a b : ℕ} (ha : 0 < a) (hb : 0 < b)

/-- Identify the two diagonal blocks with the ordinary product group. -/
def twoFactorLeviEquiv : LeviGroup (F := F) (composition ha hb) ≃*
    GeneralLinear a F × GeneralLinear b F where
  toEquiv := piFinTwoEquiv (fun i => GeneralLinear ((composition ha hb).blocksFun i) F)
  map_mul' _ _ := rfl

variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- The actual positive two-block induction, allowing reducible factors. -/
abbrev twoFactorInduction (σ : Representation K (GeneralLinear a F) V)
    (τ : Representation K (GeneralLinear b F) W) :=
  parabolicInduction (composition ha hb)
    ((externalTensor σ τ).comp (twoFactorLeviEquiv ha hb).toMonoidHom)

/-- The two-factor Jacquet module, with its acting Levi written as a product. -/
abbrev twoFactorJacquet (π : Representation K (GeneralLinear (a + b) F) U) :=
  ((BlockDecomposition.ofComposition (composition ha hb)).jacquet π).comp
    (twoFactorLeviEquiv ha hb).symm.toMonoidHom

variable [Finite F] [CharZero K] [IsAlgClosed K]
  [Module.Finite K U] [Module.Finite K V] [Module.Finite K W]

omit [IsAlgClosed K] [Module.Finite K U] [Module.Finite K V] [Module.Finite K W] in
/-- Binary parabolic induction and its Jacquet functor give the same intertwining dimension. -/
theorem twoFactorInduction_finrank_hom
    (π : Representation K (GeneralLinear (a + b) F) U)
    (σ : Representation K (GeneralLinear a F) V)
    (τ : Representation K (GeneralLinear b F) W) :
    Module.finrank K (π.IntertwiningMap (twoFactorInduction ha hb σ τ)) =
      Module.finrank K (Representation.IntertwiningMap (twoFactorJacquet ha hb π)
        (externalTensor σ τ)) :=
  ((BlockDecomposition.ofComposition (composition ha hb)).adjunction π
    ((externalTensor σ τ).comp (twoFactorLeviEquiv ha hb).toMonoidHom)).finrank_eq.trans
      (intertwiningTargetCompEquiv (twoFactorLeviEquiv ha hb)
        ((BlockDecomposition.ofComposition (composition ha hb)).jacquet π)
        (externalTensor σ τ)).finrank_eq

/-- Decompose the first inducing factor into its actual irreducible constituents. -/
theorem twoFactorInduction_finrank_hom_eq_sum_left
    (π : Representation K (GeneralLinear (a + b) F) U)
    (σ : Representation K (GeneralLinear a F) V)
    (τ : Representation K (GeneralLinear b F) W) :
    Module.finrank K (π.IntertwiningMap (twoFactorInduction ha hb σ τ)) =
      ∑ η : IrreducibleCharacter K (GeneralLinear a F), multiplicity η σ *
        Module.finrank K (π.IntertwiningMap (twoFactorInduction ha hb η.representation τ)) := by
  rw [twoFactorInduction_finrank_hom, finrank_hom_externalTensor_eq_sum_left]
  apply Finset.sum_congr rfl
  intro η _
  rw [twoFactorInduction_finrank_hom]

/-- Changing the two factors to representations with the same characters
gives an equivalence of the actual induced-function representations. -/
def twoFactorInductionEquivOfCharacters
    {V' W' : Type*} [AddCommGroup V'] [Module K V'] [Module.Finite K V']
    [AddCommGroup W'] [Module K W'] [Module.Finite K W']
    (σ : Representation K (GeneralLinear a F) V)
    (τ : Representation K (GeneralLinear b F) W)
    (σ' : Representation K (GeneralLinear a F) V')
    (τ' : Representation K (GeneralLinear b F) W')
    (hσ : σ.character = σ'.character) (hτ : τ.character = τ'.character) :
    (twoFactorInduction ha hb σ τ).Equiv (twoFactorInduction ha hb σ' τ') := by
  have he : (externalTensor σ τ).character = (externalTensor σ' τ').character := by
    funext g
    rcases g with ⟨g, h⟩
    rw [externalTensor_character, externalTensor_character, hσ, hτ]
  let e := Classical.choice ((representation_equiv_iff_character_eq _ _).mpr he)
  exact coindEquiv (parabolic (composition ha hb)).subtype
    (representationCompEquiv (leviProjection (composition ha hb))
      (representationCompEquiv (twoFactorLeviEquiv ha hb).toMonoidHom e))

omit [IsAlgClosed K] in
/-- Character equality in the factors is preserved by the actual binary induction. -/
theorem twoFactorInduction_character_congr
    {V' W' : Type*} [AddCommGroup V'] [Module K V'] [Module.Finite K V']
    [AddCommGroup W'] [Module K W'] [Module.Finite K W']
    (σ : Representation K (GeneralLinear a F) V)
    (τ : Representation K (GeneralLinear b F) W)
    (σ' : Representation K (GeneralLinear a F) V')
    (τ' : Representation K (GeneralLinear b F) W')
    (hσ : σ.character = σ'.character) (hτ : τ.character = τ'.character) :
    (twoFactorInduction ha hb σ τ).character =
      (twoFactorInduction ha hb σ' τ').character :=
  Representation.char_iso
    (twoFactorInductionEquivOfCharacters ha hb σ τ σ' τ' hσ hτ)

end FiniteGeneralLinear

namespace FiniteGeneralLinear.CuspidalBranching

variable {F : Type*} [Field F] [Finite F] {a b : ℕ} (ha : 0 < a) (hb : 0 < b)

/-- The binary tensor convention agrees with the already constructed branching induction. -/
theorem twoFactorInduction_irreducibles_character
    (ξ : IrreducibleCharacter ℂ (GeneralLinear a F))
    (ρ : IrreducibleCharacter ℂ (GeneralLinear b F)) :
    Representation.character
      (V := ParabolicInductionSpace (composition ha hb)
        ((externalTensor ξ.representation ρ.representation).comp
          (twoFactorLeviEquiv ha hb).toMonoidHom))
      (twoFactorInduction ha hb ξ.representation ρ.representation) =
      Representation.character (V := SuccessorSpace ha hb ξ ρ)
        (successorInduction ha hb ξ ρ) := by
  let e := twoFactorLeviEquiv (F := F) ha hb
  let U := TensorProduct ℂ (Fin ξ.dimension → ℂ) (Fin ρ.dimension → ℂ)
  let W := PiTensorProduct ℂ (fun i : Fin 2 => Fin (factorFamily ha hb ξ ρ i).dimension → ℂ)
  have hchar : Representation.character
      ((externalTensor ξ.representation ρ.representation).comp e.toMonoidHom) =
      (externalTensorFamily (fun i => (factorFamily ha hb ξ ρ i).representation)).character := by
    funext g
    change (externalTensor ξ.representation ρ.representation).character (e g) = _
    rw [externalTensor_character, externalTensorFamily_character]
    change ξ.representation.character (g 0) * ρ.representation.character (g 1) =
      ∏ i : Fin 2, (factorFamily ha hb ξ ρ i).representation.character (g i)
    rw [Fin.prod_univ_two]
    rfl
  obtain ⟨u⟩ := (representation_equiv_iff_character_eq (V := U) (W := W) _ _).mpr hchar
  exact Representation.char_iso (coindEquiv (V := U) (W := W)
    (FiniteGeneralLinear.parabolic (composition ha hb)).subtype
    (representationCompEquiv (V := U) (W := W) (leviProjection (composition ha hb)) u))

end FiniteGeneralLinear.CuspidalBranching
