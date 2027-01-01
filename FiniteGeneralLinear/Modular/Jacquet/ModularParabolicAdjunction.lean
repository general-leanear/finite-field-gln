module

public import FiniteGeneralLinear.Modular.Jacquet.ModularJacquetAdjunction
public import FiniteGeneralLinear.ParabolicInduction.Blocks.Cardinality
public import FiniteGeneralLinear.ParabolicInduction.Products.ParabolicAdjunction

/-!
# Parabolic Jacquet adjunction in nondefining characteristic

The block-unipotent radical has order a power of the cardinality of the
base field. Hence Jacquet adjunction works over any coefficient field in
which that cardinality is nonzero, including modular coefficient fields
whose characteristic divides the order of the ambient general linear group.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open BlockDecomposition

variable {F k V W : Type*} [Field F] [Finite F] [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {n : ℕ}

/-- A block-unipotent radical has invertible order whenever the cardinality
of the base field is nonzero in the coefficient field. -/
theorem BlockDecomposition.unipotent_card_ne_zero (D : BlockDecomposition n)
    (hq : (Nat.card F : k) ≠ 0) : (Nat.card (D.projection (F := F)).ker : k) ≠ 0 := by
  classical
  let : Fintype F := Fintype.ofFinite F
  have hc : Nat.card (D.projection (F := F)).ker =
      Nat.card F ^ Fintype.card D.UpperPositions := by
    simpa only [Nat.card_eq_fintype_card] using D.card_unipotent (F := F)
  rw [hc, Nat.cast_pow]
  exact pow_ne_zero _ hq

/-- Frobenius reciprocity and Jacquet adjunction for any block decomposition
in nondefining characteristic. -/
def BlockDecomposition.modularAdjunction (D : BlockDecomposition n)
    (hq : (Nat.card F : k) ≠ 0) (ρ : Representation k (GeneralLinear n F) V)
    (σ : Representation k (D.Levi (F := F)) W) :
    ρ.IntertwiningMap (D.induction σ) ≃ₗ[k] Representation.IntertwiningMap (D.jacquet ρ) σ := by
  let : Fintype (D.projection (F := F)).ker := Fintype.ofFinite _
  have hc : (Fintype.card (D.projection (F := F)).ker : k) ≠ 0 := by
    simpa only [Nat.card_eq_fintype_card] using D.unipotent_card_ne_zero (k := k) hq
  exact (inductionHomEquiv ρ (σ.comp D.projection)).trans
    (modularSplitJacquetAdjunction D.projection D.sectionHom D.projection_section hc
      (ρ.comp D.parabolic.subtype) σ)

/-- The same Jacquet adjunction for a standard composition parabolic. -/
def modularParabolicAdjunction (μ : Composition n) (hq : (Nat.card F : k) ≠ 0)
    (ρ : Representation k (GeneralLinear n F) V)
    (σ : Representation k (LeviGroup (F := F) μ) W) :
    ρ.IntertwiningMap (parabolicInduction μ σ) ≃ₗ[k]
      Representation.IntertwiningMap (parabolicJacquet μ ρ) σ :=
  (BlockDecomposition.ofComposition μ).modularAdjunction hq ρ σ

end FiniteGeneralLinear
