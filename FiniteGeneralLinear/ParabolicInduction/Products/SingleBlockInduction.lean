module

public import FiniteGeneralLinear.ParabolicInduction.Products.SingleBlock
public import FiniteGeneralLinear.FiniteGroup.Induction.InductionRelabeling
public import Mathlib.RepresentationTheory.Character

/-!
# Induction with one nonempty block

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.BlockDecomposition

variable {n : ℕ} (D : BlockDecomposition n) {F k V : Type*} [Field F] [Field k]
  [AddCommGroup V] [Module k V]

/-- The inclusion of a one-block parabolic is a group isomorphism. -/
def parabolicWholeEquiv (hD : D.active.card ≤ 1) : D.parabolic (F := F) ≃* GeneralLinear n F :=
  MulEquiv.ofBijective D.parabolic.subtype
    ⟨Subtype.val_injective, fun g => ⟨⟨g, by rw [D.parabolic_eq_top hD]; trivial⟩, rfl⟩⟩

/-- Induction for a single positive block is transport along its diagonal embedding. -/
def inductionSingleBlockEquiv (hD : D.active.card ≤ 1)
    (σ : Representation k (D.Levi (F := F)) V) :
    Representation.Equiv (D.induction σ)
      (σ.comp (D.embeddingEquiv hD).symm.toMonoidHom) := by
  let e := D.parabolicWholeEquiv (F := F) hD
  have hσ : (σ.comp D.projection).comp e.symm.toMonoidHom =
      σ.comp (D.embeddingEquiv hD).symm.toMonoidHom := by
    apply MonoidHom.ext
    intro g
    change σ (D.projection (e.symm g)) = σ ((D.embeddingEquiv hD).symm g)
    congr 1
    apply (D.embeddingEquiv hD).injective
    change D.embedding (D.projection (e.symm g)) = _
    rw [D.embedding_projection hD, MulEquiv.apply_symm_apply]
    exact e.apply_symm_apply g
  let t : Representation.Equiv ((σ.comp D.projection).comp e.symm.toMonoidHom)
      (σ.comp (D.embeddingEquiv hD).symm.toMonoidHom) := by
    rw [hσ]
    exact Representation.Equiv.refl _
  exact (coindOfEquiv e (σ.comp D.projection)).trans t

/-- The single coordinate block, also allowing degree zero. -/
abbrev single (n : ℕ) : BlockDecomposition n where
  length := 1
  size _ := n
  coordinates := Equiv.uniqueSigma (fun _ : Fin 1 => Fin n)

theorem single_active_card_le_one (n : ℕ) : (single n).active.card ≤ 1 := by
  calc
    (single n).active.card ≤ Fintype.card (Fin 1) := Finset.card_le_univ _
    _ = 1 := Fintype.card_fin _

@[simp]
theorem single_embedding (d : (single n).Levi (F := F)) :
    (single n).embedding d = d (0 : Fin 1) := by
  apply Units.ext
  ext a b
  change ((single n).embedding d).val
    ((single n).coordinates ⟨(0 : Fin 1), a⟩) ((single n).coordinates ⟨(0 : Fin 1), b⟩) = _
  rw [(single n).embedding_apply, Matrix.blockDiagonal'_apply_eq]

/-- The external tensor product over the single block is the original
representation, after the canonical identification of the Levi group. -/
def singleBlockTensorEquiv (τ : Representation k (GeneralLinear n F) V) :
    Representation.Equiv ((externalTensorFamily (fun _ : Fin 1 => τ)).comp
      ((single n).embeddingEquiv (single_active_card_le_one n)).symm.toMonoidHom) τ := by
  let D := single n
  let hD := single_active_card_le_one n
  have hc (g : GeneralLinear n F) : (D.embeddingEquiv hD).symm g 0 = g := by
    have h := single_embedding ((D.embeddingEquiv hD).symm g)
    change (D.embeddingEquiv hD) ((D.embeddingEquiv hD).symm g) = _ at h
    rw [MulEquiv.apply_symm_apply] at h
    exact h.symm
  refine Representation.Equiv.mk (PiTensorProduct.subsingletonEquiv (0 : Fin 1)) ?_
  intro g
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro f
  change PiTensorProduct.subsingletonEquiv (0 : Fin 1)
      (PiTensorProduct.map (fun i : Fin 1 => τ ((D.embeddingEquiv hD).symm g i))
        (PiTensorProduct.tprod k f)) =
    τ g (PiTensorProduct.subsingletonEquiv (0 : Fin 1) (PiTensorProduct.tprod k f))
  rw [PiTensorProduct.map_tprod, PiTensorProduct.subsingletonEquiv_apply_tprod,
    PiTensorProduct.subsingletonEquiv_apply_tprod, hc]

/-- Induction of a single tensor factor is naturally the original
representation, without any characteristic restriction. -/
def singleFactorInductionEquiv (τ : Representation k (GeneralLinear n F) V) :
    ((single n).induction (externalTensorFamily (fun _ : Fin 1 => τ))).Equiv τ :=
  ((single n).inductionSingleBlockEquiv (single_active_card_le_one n)
    (externalTensorFamily (fun _ : Fin 1 => τ))).trans (singleBlockTensorEquiv τ)

/-- A single block has the original inducing character, under the evident group identification. -/
theorem single_induction_character
    (σ : Representation k ((single n).Levi (F := F)) V) (g : GeneralLinear n F) :
    Representation.character ((single n).induction σ) g = σ.character (fun _ => g) := by
  rw [Representation.char_iso
    ((single n).inductionSingleBlockEquiv (single_active_card_le_one n) σ)]
  change σ.character (((single n).embeddingEquiv (single_active_card_le_one n)).symm g) = _
  congr 1
  apply ((single n).embeddingEquiv (single_active_card_le_one n)).injective
  rw [MulEquiv.apply_symm_apply]
  exact (single_embedding (fun _ => g)).symm

end FiniteGeneralLinear.BlockDecomposition
