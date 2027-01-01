module

public import FiniteGeneralLinear.ParabolicInduction.Products.StandardIntertwiner
public import FiniteGeneralLinear.ParabolicInduction.Blocks.TwoBlockComposition
public import FiniteGeneralLinear.Whittaker.Classification.ParabolicWhittaker
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorCharacterSpaces
public import FiniteGeneralLinear.FiniteGroup.Induction.InductionRelabeling
public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterSpaceEquivalence

/-! # Whittaker multiplicity for the two-factor induction model

## References

- SoudryZelingher2023, §2B1 (Whittaker models and uniqueness); Math738Lectures, Chapter 6,
  Whittaker vectors and multiplicity one.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

open scoped TensorProduct
open BlockDecomposition Whittaker FiniteGeneralLinear.ParabolicInduction

variable {F : Type*} [Field F] {n m N : ℕ}
  (hn : 0 < n) (hm : 0 < m) (hN : n + m = N)

/-- Identify the Levi group of a positive two-part composition with the product of its two
general-linear groups. -/
def compositionLeviEquiv : LeviGroup (F := F) (twoComposition hn hm hN) ≃*
    GeneralLinear n F × GeneralLinear m F where
  toEquiv := piFinTwoEquiv (fun i => GeneralLinear ((twoComposition hn hm hN).blocksFun i) F)
  map_mul' _ _ := rfl

/-- Identify the coordinate-block parabolic with the standard parabolic for the same positive
composition. -/
def compositionParabolicEquiv :
    (two (finSumFinEquiv.trans (finCongr hN))).parabolic (F := F) ≃*
      FiniteGeneralLinear.parabolic (F := F) (twoComposition hn hm hN) :=
  MulEquiv.subgroupCongr
    (congrArg (fun D : BlockDecomposition N => D.parabolic (F := F))
      (ofComposition_twoComposition hn hm hN)).symm

theorem composition_embedding_zero (i : Fin n) :
    (twoComposition hn hm hN).embedding (0 : Fin 2) i =
      (finSumFinEquiv.trans (finCongr hN)) (.inl i) := by
  apply Fin.ext
  change 0 + i.val = i.val
  exact Nat.zero_add _

theorem composition_embedding_one (i : Fin m) :
    (twoComposition hn hm hN).embedding (1 : Fin 2) i =
      (finSumFinEquiv.trans (finCongr hN)) (.inr i) := rfl

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (π : Representation ℂ (GeneralLinear n F) V)
  (σ : Representation ℂ (GeneralLinear m F) W)

/-- The external tensor product pulled back to the Levi group of the positive two-part
composition. -/
def compositionInducing : Representation ℂ
    (LeviGroup (F := F) (twoComposition hn hm hN)) (V ⊗[ℂ] W) :=
  (externalTensor π σ).comp (compositionLeviEquiv hn hm hN).toMonoidHom

theorem compositionInducing_projection
    (p : (two (finSumFinEquiv.trans (finCongr hN))).parabolic (F := F)) :
    inflate (twoComposition hn hm hN) (compositionInducing hn hm hN π σ)
        (compositionParabolicEquiv hn hm hN p) =
      blockInducing (finSumFinEquiv.trans (finCongr hN)) π σ p := by
  change externalTensor π σ
      (compositionLeviEquiv hn hm hN (leviProjection (twoComposition hn hm hN)
        (compositionParabolicEquiv hn hm hN p))) = externalTensor π σ _
  congr 1
  apply Prod.ext <;> apply Units.ext <;> ext i j
  · change p.val.val ((twoComposition hn hm hN).embedding (0 : Fin 2) i)
        ((twoComposition hn hm hN).embedding (0 : Fin 2) j) = _
    rw [composition_embedding_zero, composition_embedding_zero]
    rfl
  · change p.val.val ((twoComposition hn hm hN).embedding (1 : Fin 2) i)
        ((twoComposition hn hm hN).embedding (1 : Fin 2) j) = _
    rw [composition_embedding_one, composition_embedding_one]
    rfl

/-- The binary tensor model is the usual parabolic induction for the two-part composition. -/
def blockCompositionEquiv :
    (blockInduction (finSumFinEquiv.trans (finCongr hN)) π σ).Equiv
      (parabolicInduction (twoComposition hn hm hN) (compositionInducing hn hm hN π σ)) := by
  let e := compositionParabolicEquiv (F := F) hn hm hN
  have he : (blockInducing (finSumFinEquiv.trans (finCongr hN)) π σ).comp e.symm.toMonoidHom =
      inflate (twoComposition hn hm hN) (compositionInducing hn hm hN π σ) := by
    apply MonoidHom.ext
    intro p
    exact (compositionInducing_projection hn hm hN π σ (e.symm p)).symm.trans
      (congrArg _ (e.apply_symm_apply p))
  let eρ : Representation.Equiv
      ((blockInducing (finSumFinEquiv.trans (finCongr hN)) π σ).comp e.symm.toMonoidHom)
      (inflate (twoComposition hn hm hN) (compositionInducing hn hm hN π σ)) :=
    Representation.Equiv.mk (LinearEquiv.refl ℂ (V ⊗[ℂ] W)) (by rw [he]; intro p; rfl)
  exact (coindDomainTransport e (FiniteGeneralLinear.parabolic (twoComposition hn hm hN)).subtype
    (blockInducing (finSumFinEquiv.trans (finCongr hN)) π σ)).trans
      (coindEquiv (FiniteGeneralLinear.parabolic (twoComposition hn hm hN)).subtype eρ)

@[simp] theorem blockCompositionEquiv_apply_val
    (f : InducedSpace (two (finSumFinEquiv.trans (finCongr hN))).parabolic
      (blockInducing (finSumFinEquiv.trans (finCongr hN)) π σ)) :
    (blockCompositionEquiv hn hm hN π σ f).val = f.val := rfl

@[simp] theorem blockCompositionEquiv_symm_apply_val
    (f : InducedSpace (FiniteGeneralLinear.parabolic (twoComposition hn hm hN))
      (inflate (twoComposition hn hm hN) (compositionInducing hn hm hN π σ))) :
    ((blockCompositionEquiv hn hm hN π σ).symm f).val = f.val := rfl

variable [Finite F] [Module.Finite ℂ V] [Module.Finite ℂ W]

open Classical in
theorem finrank_vectors_compositionInduction (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) :
    Module.finrank ℂ (vectors
      (parabolicInduction (twoComposition hn hm hN) (compositionInducing hn hm hN π σ)) ψ) =
      Module.finrank ℂ (vectors π ψ) * Module.finrank ℂ (vectors σ ψ) := by
  let := Fintype.ofFinite F
  rw [(parabolicWhittakerEquiv (twoComposition hn hm hN)
    (compositionInducing hn hm hN π σ) ψ hψ).finrank_eq]
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_mul, finrank_characterSpace_eq_sum, finrank_characterSpace_eq_sum,
    finrank_characterSpace_eq_sum]
  let e : LeviUnipotent (F := F) (twoComposition hn hm hN) ≃
      upperUnipotent (F := F) n × upperUnipotent (F := F) m := piFinTwoEquiv
    (fun i => upperUnipotent (F := F) ((twoComposition hn hm hN).blocksFun i))
  have hc : Nat.card (LeviUnipotent (F := F) (twoComposition hn hm hN)) =
      Nat.card (upperUnipotent (F := F) n) * Nat.card (upperUnipotent (F := F) m) :=
    (Nat.card_congr e).trans (Nat.card_prod _ _)
  rw [hc, Nat.cast_mul, mul_inv_rev]
  have he (u : upperUnipotent (F := F) n) (v : upperUnipotent (F := F) m) :
      (leviCharacter (twoComposition hn hm hN) ψ (e.symm (u, v)) : ℂ)⁻¹ *
        Representation.character ((compositionInducing hn hm hN π σ).comp
          (leviUnipotentHom (twoComposition hn hm hN))) (e.symm (u, v)) =
      ((character ψ u : ℂ)⁻¹ * π.character u.val) *
        ((character ψ v : ℂ)⁻¹ * σ.character v.val) := by
    have hχ : (leviCharacter (twoComposition hn hm hN) ψ (e.symm (u, v)) : ℂ) =
        (character ψ u : ℂ) * (character ψ v : ℂ) := by
      change ((∏ i : Fin 2, character ψ (e.symm (u, v) i)) : ℂˣ).val = _
      rw [Fin.prod_univ_two, Units.val_mul]
      rfl
    have hρ : Representation.character ((compositionInducing hn hm hN π σ).comp
        (leviUnipotentHom (twoComposition hn hm hN))) (e.symm (u, v)) =
          π.character u.val * σ.character v.val :=
      externalTensor_character π σ u.val v.val
    rw [hχ, hρ, mul_inv_rev]
    ring
  have hs : (∑ u : LeviUnipotent (F := F) (twoComposition hn hm hN),
      (leviCharacter (twoComposition hn hm hN) ψ u : ℂ)⁻¹ *
        Representation.character ((compositionInducing hn hm hN π σ).comp
          (leviUnipotentHom (twoComposition hn hm hN))) u) =
      (∑ u : upperUnipotent (F := F) n, (character ψ u : ℂ)⁻¹ * π.character u.val) *
        (∑ v : upperUnipotent (F := F) m, (character ψ v : ℂ)⁻¹ * σ.character v.val) := by
    calc
      _ = ∑ uv : upperUnipotent (F := F) n × upperUnipotent (F := F) m,
          (leviCharacter (twoComposition hn hm hN) ψ (e.symm uv) : ℂ)⁻¹ *
            Representation.character ((compositionInducing hn hm hN π σ).comp
              (leviUnipotentHom (twoComposition hn hm hN))) (e.symm uv) :=
        (Equiv.sum_comp e.symm _).symm
      _ = _ := by rw [Fintype.sum_prod_type]; simp_rw [he]; rw [Finset.sum_mul_sum]
  rw [hs]
  simp only [Representation.character, MonoidHom.comp_apply, Subgroup.subtype_apply]
  ring

include hn hm

open Classical in
/-- Whittaker multiplicities multiply in the actual binary induction model. -/
theorem finrank_vectors_twoBlockInduction (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) :
    Module.finrank ℂ (vectors
      (blockInduction (finSumFinEquiv.trans (finCongr hN)) π σ) ψ) =
      Module.finrank ℂ (vectors π ψ) * Module.finrank ℂ (vectors σ ψ) := by
  rw [(characterSpaceEquiv
    (representationCompEquiv (upperUnipotent N).subtype
      (blockCompositionEquiv hn hm hN π σ)) (character ψ)).finrank_eq]
  exact finrank_vectors_compositionInduction hn hm hN π σ ψ hψ

theorem blockInduction_whittakerType (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (hπ : IsWhittakerType π ψ) (hσ : IsWhittakerType σ ψ) :
    IsWhittakerType (blockInduction (finSumFinEquiv.trans (finCongr hN)) π σ) ψ := by
  change Module.finrank ℂ (vectors _ ψ) = 1
  rw [finrank_vectors_twoBlockInduction hn hm hN π σ ψ hψ, hπ, hσ, one_mul]

end FiniteGeneralLinear.Whittaker
