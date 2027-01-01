module

public import FiniteGeneralLinear.FiniteGroup.TensorFamilies.TensorFamilyCharacters
public import FiniteGeneralLinear.FiniteGroup.Characters.CharacterEquivalence
public import FiniteGeneralLinear.FiniteGroup.TensorFamilies.TensorFamilySplit

/-! # Two-factor tensor products as tensor families -/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k : Type*} [Field k]
  {G V : Fin 2 → Type*} [∀ i, Group (G i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- Identify a dependent product of two groups with their ordinary binary product. -/
def piFinTwoMulEquiv : (∀ i, G i) ≃* G 0 × G 1 where
  toEquiv := piFinTwoEquiv G
  map_mul' _ _ := rfl

/-- A binary tensor product agrees with the two-element tensor family by
the canonical tensor splitting, in arbitrary coefficient characteristic. -/
def externalTensorFamilyTwoEquiv (ρ : ∀ i, Representation k (G i) (V i)) :
    (externalTensorFamily ρ).Equiv
      ((externalTensor (ρ 0) (ρ 1)).comp piFinTwoMulEquiv.toMonoidHom) := by
  let J := ({(1 : Fin 2)}ᶜ : Set (Fin 2))
  let j : J := ⟨0, by decide⟩
  let : Subsingleton J := ⟨by
    intro a b
    apply Subtype.ext
    apply Fin.ext
    have ha : a.val.val ≠ 1 := fun h => a.property (Fin.ext h)
    have hb : b.val.val ≠ 1 := fun h => b.property (Fin.ext h)
    have hla := a.val.isLt
    have hlb := b.val.isLt
    omega⟩
  let e := (PiTensorProduct.equivPiTensorComplSingletonTensor k V 1).trans
    (TensorProduct.congr (PiTensorProduct.subsingletonEquiv j) (LinearEquiv.refl k (V 1)))
  refine Representation.Equiv.mk e ?_
  intro g
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  change e (PiTensorProduct.map (fun i => ρ i (g i)) (PiTensorProduct.tprod k x)) =
    TensorProduct.map (ρ 0 (g 0)) (ρ 1 (g 1)) (e (PiTensorProduct.tprod k x))
  simp only [e, LinearEquiv.trans_apply, PiTensorProduct.map_tprod,
    PiTensorProduct.equivPiTensorComplSingletonTensor_tprod, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, TensorProduct.map_tmul]
  have h₁ := PiTensorProduct.subsingletonEquiv_apply_tprod (R := k)
    (s := fun i : J => V i) j (fun i => ρ i (g i) (x i))
  have h₂ := PiTensorProduct.subsingletonEquiv_apply_tprod (R := k)
    (s := fun i : J => V i) j (fun i => x i)
  exact (congrArg (fun z : V 0 => TensorProduct.tmul k z (ρ 1 (g 1) (x 1))) h₁).trans
    (congrArg (fun z : V 0 => TensorProduct.tmul k (ρ 0 (g 0) z)
      (ρ 1 (g 1) (x 1))) h₂).symm

end FiniteGeneralLinear
