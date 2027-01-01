module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.TwoBlocks
public import FiniteGeneralLinear.ParabolicInduction.Support.BlockSupportProduct
public import FiniteGeneralLinear.ParabolicInduction.Support.CuspidalSupportDegree
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.ProductConstituents

/-! # Cuspidal support of constituents of a Jacquet module -/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open BlockDecomposition
open scoped TensorProduct

variable {F k U V : Type*} [Field F] [Finite F] [Field k] [CharZero k] [IsAlgClosed k]
  [AddCommGroup U] [Module k U] [Module.Finite k U]
  [AddCommGroup V] [Module k V] [Module.Finite k V] {n a b : ℕ}

/-- Restrict a two-block Jacquet module to its first general-linear factor. -/
abbrev twoFirstJacquet (e : Fin a ⊕ Fin b ≃ Fin n)
    (π : Representation k (GeneralLinear n F) V) :=
  ((two e).jacquet π).comp
    ((twoLeviEquiv e).symm.toMonoidHom.comp (MonoidHom.inl (GeneralLinear a F) (GeneralLinear b F)))

-- Comparing the tensor characters unfolds nested multiplicity and Jacquet spaces.
/-- A first-factor Jacquet constituent has cuspidal support contained in the original support.

Reference: Carmon2023, Propositions 3.2–3.4 (parabolic-induction
construction and basic
identities), and Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4,
section on parabolic induction.
-/
theorem cuspidalSupport_le_of_twoFirstJacquet
    (e : Fin a ⊕ Fin b ≃ Fin n)
    (π : Representation k (GeneralLinear n F) V) [Representation.IsIrreducible π]
    (τ : Representation k (GeneralLinear a F) U) [Representation.IsIrreducible τ]
    (A : τ.IntertwiningMap (twoFirstJacquet e π)) (hA : A ≠ 0) :
    cuspidalSupport τ ≤ cuspidalSupport π := by
  classical
  let D := two e
  let E := twoLeviEquiv (F := F) e
  let J := D.jacquet π
  let J' := J.comp E.symm.toMonoidHom
  obtain ⟨T, hT, B, hB⟩ := exists_product_constituent τ J' A hA
  let := hT
  let : AddCommGroup T.toSubmodule := Module.addCommMonoidToAddCommGroup k
  let : Module k T.toSubmodule := T.toSubmodule.module
  let χ₀ : IrreducibleCharacter k (GeneralLinear a F) :=
    IrreducibleCharacter.ofRepresentation (V := U) τ
  let χ₁ : IrreducibleCharacter k (GeneralLinear b F) :=
    IrreducibleCharacter.ofRepresentation (V := T.toSubmodule) T.toRepresentation
  let χ : ∀ i : Fin 2, IrreducibleCharacter k (GeneralLinear (twoSizes a b i) F) :=
    Fin.cases χ₀ (fun _ => χ₁)
  let ρ := externalTensorFamily (fun i => (χ i).representation)
  let ρ' : Representation k (D.Levi (F := F)) _ :=
    (externalTensor (V := U) (W := T.toSubmodule) τ T.toRepresentation).comp E.toMonoidHom
  have hc : ρ'.character = ρ.character := by
    funext g
    have ht := externalTensorFamily_character (fun i => (χ i).representation) g
    change ρ.character g = _ at ht
    rw [ht, Fin.prod_univ_two]
    simp only [IrreducibleCharacter.representation_character]
    change Representation.character (V := U ⊗[k] T.toSubmodule)
      (externalTensor (V := U) (W := T.toSubmodule) τ T.toRepresentation) (g 0, g 1) =
      Representation.character (V := U) τ (g 0) *
        Representation.character (V := T.toSubmodule) T.toRepresentation (g 1)
    exact externalTensor_character (k := k) (G := GeneralLinear a F) (H := GeneralLinear b F)
      (V := U) (W := T.toSubmodule)
      τ T.toRepresentation (g 0) (g 1)
  let B' : ρ'.IntertwiningMap J :=
    ⟨B.toLinearMap, fun g => by
      have he := B.isIntertwining' (E g)
      change B.toLinearMap.comp (ρ' g) = (J (E.symm (E g))).comp B.toLinearMap at he
      simpa only [E.symm_apply_apply] using he⟩
  have hB' : B' ≠ 0 := by
    intro he
    apply hB
    exact Representation.IntertwiningMap.ext
      (congrArg (fun C : ρ'.IntertwiningMap J => C.toLinearMap) he)
  have hm : Module.finrank k (π.IntertwiningMap (D.induction ρ)) ≠ 0 := by
    rw [(D.adjunction π ρ).finrank_eq,
      ← finrank_intertwining_character_congr_right J ρ' ρ hc,
      finrank_intertwining_comm]
    exact Nat.ne_of_gt ((Module.finrank_pos_iff_exists_ne_zero (R := k)).mpr ⟨B', hB'⟩)
  have hs := D.cuspidalSupport_of_induction_multiplicity_ne_zero
    (fun i => (χ i).representation) π hm
  rw [hs, Fin.sum_univ_two]
  have hτ : cuspidalSupport τ = cuspidalSupport χ₀.representation := by
    obtain ⟨L⟩ := (representation_equiv_iff_character_eq (V := U)
      (W := Fin χ₀.dimension → k) τ χ₀.representation).mpr
      (IrreducibleCharacter.representation_character χ₀).symm
    exact cuspidalSupport_equiv L
  rw [hτ]
  exact le_add_right le_rfl

end FiniteGeneralLinear
