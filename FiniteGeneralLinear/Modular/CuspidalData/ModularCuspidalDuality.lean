module

public import FiniteGeneralLinear.Modular.CuspidalData.ModularCuspidalData
public import FiniteGeneralLinear.Modular.Jacquet.ModularJacquetDualVanishing
public import FiniteGeneralLinear.Modular.Jacquet.ModularParabolicAdjunction
public import FiniteGeneralLinear.ParabolicInduction.Products.Duality
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorEquivalences
public import FiniteGeneralLinear.FiniteGroup.Duality.DualSubrepresentations

/-!
# Dual cuspidal inducing data in nondefining characteristic

Only the orders of the unipotent radicals must be invertible to preserve
cuspidality under contragredience. The actual induction and tensor pairings
then identify the dual of a cuspidal induction with the induction of the
dual factors. An embedding dualizes to a surjection; no semisimplicity is
used to change that direction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F k V : Type*} [Field F] [Finite F] [Field k]
  [AddCommGroup V] [Module k V] {n : ℕ}

/-- Cuspidality survives duality when the base-field cardinality is nonzero
in the coefficient field, since every unipotent radical has invertible order. -/
theorem IsCuspidal.dual_of_card_ne_zero
    {ρ : Representation k (GeneralLinear n F) V} (hρ : IsCuspidal ρ)
    (hq : (Nat.card F : k) ≠ 0) : IsCuspidal ρ.dual := by
  intro μ hμ
  change jacquet ρ.dual ((leviProjection μ).ker.map (parabolic μ).subtype) 1 = ⊥
  rw [← jacquet_trivial_map]
  exact jacquet_dual_trivial_eq_bot_of_card_ne_zero (ρ.comp (parabolic μ).subtype)
    (leviProjection μ).ker ((BlockDecomposition.ofComposition μ).unipotent_card_ne_zero hq)
    (hρ.jacquet_kernel_eq_bot ρ μ hμ)

namespace ModularCuspidalData

variable (D : ModularCuspidalData F k n) (hq : (Nat.card F : k) ≠ 0)

/-- Replace the actual cuspidal factors by their dual isomorphism classes,
retaining the original ordered block decomposition. -/
def dual : ModularCuspidalData F k n := by
  let : ∀ i, Representation.IsIrreducible (D.factor i).dual := fun i =>
    dual_irreducible (D.factor i)
  let c i := IrreducibleRepresentationClass.ofRepresentation (D.factor i).dual
  refine ⟨D.blocks, D.positive, c, ?_⟩
  intro i
  obtain ⟨e⟩ := (IrreducibleRepresentationClass.ofRepresentation_eq_iff
    (D.factor i).dual (c i).representation).mp
      (IrreducibleRepresentationClass.ofRepresentation_representation (c i)).symm
  exact ((D.cuspidal i).dual_of_card_ne_zero hq).of_equiv e

/-- The representative selected for a dual cuspidal label is equivalent
to the dual of the original factor. -/
def dualFactorEquiv (i : Fin D.blocks.length) :
    (D.factor i).dual.Equiv ((D.dual hq).factor i) := by
  let : Representation.IsIrreducible (D.factor i).dual := dual_irreducible (D.factor i)
  let c := IrreducibleRepresentationClass.ofRepresentation (D.factor i).dual
  change (D.factor i).dual.Equiv c.representation
  apply Classical.choice
  apply (IrreducibleRepresentationClass.ofRepresentation_eq_iff _ _).mp
  exact (IrreducibleRepresentationClass.ofRepresentation_representation c).symm

/-- The dual of the original cuspidal induction is the actual induction
of the dual cuspidal data in nondefining characteristic. -/
def dualInductionEquiv : D.induced.dual.Equiv (D.dual hq).induced :=
  (D.blocks.inductionDualEquiv D.factor).trans
    (coindEquiv D.blocks.parabolic.subtype
      (representationCompEquiv D.blocks.projection
        (externalTensorFamilyEquiv (D.dualFactorEquiv hq))))

/-- Dualizing an embedding in the original cuspidal induction gives a
surjection from the induction of the dual cuspidal data. -/
theorem dual_induced_surjects (ρ : Representation k (GeneralLinear n F) V)
    (hρ : D.Embeds ρ) :
    ∃ T : (D.dual hq).induced.IntertwiningMap ρ.dual, Function.Surjective T := by
  obtain ⟨I, hI⟩ := hρ
  let T := intertwiningDualMap I
  have hT : Function.Surjective T :=
    LinearMap.dualMap_surjective_of_injective (f := I.toLinearMap) hI
  exact ⟨T.comp (D.dualInductionEquiv hq).symm.toIntertwiningMap,
    hT.comp (D.dualInductionEquiv hq).symm.toLinearEquiv.surjective⟩

end ModularCuspidalData

end FiniteGeneralLinear
