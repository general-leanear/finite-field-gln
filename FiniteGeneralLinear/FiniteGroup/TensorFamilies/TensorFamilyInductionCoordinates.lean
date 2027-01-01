module

public import FiniteGeneralLinear.FiniteGroup.Induction.InductionDimension
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorProduct
public import FiniteGeneralLinear.LinearAlgebra.TensorFamilyFunctions

/-!
# Coinduction on a finite product

Coset coordinates for induction from a product of subgroups are indexed by
a family of right cosets. For a finite family of finite groups, these
coordinates give the natural equivalence between coinduction of a tensor
family and the tensor family of coinductions in arbitrary characteristic.
-/

@[expose] public section

noncomputable section
namespace FiniteGeneralLinear
open scoped TensorProduct

variable {k I : Type*} [Field k] {G V : I → Type*}
  [∀ i, Group (G i)] [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  (H : ∀ i, Subgroup (G i)) (ρ : ∀ i, Representation k (H i) (V i))

/-- Evaluate a coinduced function on the chosen representatives of every
factor's right coset. -/
def familyProductCoindCosetEquiv :
    Representation.coindV (MonoidHom.piMap (fun i => (H i).subtype))
      (externalTensorFamily ρ) ≃ₗ[k] ((∀ i, RightCosets (H i)) → ⨂[k] i, V i) where
  toFun f q := f.val (fun i => (q i).out)
  invFun F := ⟨fun x => (externalTensorFamily ρ) (fun i => rightCosetFactor (H i) (x i))
      (F (fun i => rightCoset (H i) (x i))), by
    intro h x
    have hf : (fun i => rightCosetFactor (H i) ((h i).val * x i)) =
        h * (fun i => rightCosetFactor (H i) (x i)) := by
      funext i
      exact rightCosetFactor_mul (H i) (h i) (x i)
    have hq : (fun i => rightCoset (H i) ((h i).val * x i)) =
        (fun i => rightCoset (H i) (x i)) := by
      funext i
      exact rightCoset_mul (H i) (h i) (x i)
    change (externalTensorFamily ρ)
      (fun i => rightCosetFactor (H i) ((h i).val * x i))
      (F (fun i => rightCoset (H i) ((h i).val * x i))) = _
    rw [hf, hq, map_mul, Module.End.mul_apply]⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    have hf := f.property (fun i => rightCosetFactor (H i) (x i))
      (fun i => (rightCoset (H i) (x i)).out)
    have he : (fun i => (rightCosetFactor (H i) (x i)).val *
        (rightCoset (H i) (x i)).out) = x := by
      funext i
      simp [rightCosetFactor, mul_assoc]
    change f.val (fun i => (rightCosetFactor (H i) (x i)).val *
      (rightCoset (H i) (x i)).out) = _ at hf
    rw [he] at hf
    exact hf.symm
  right_inv F := by
    funext q
    have hf : (fun i => rightCosetFactor (H i) (q i).out) = 1 := by
      funext i
      exact rightCosetFactor_out (H i) (q i)
    have hq : (fun i => rightCoset (H i) (q i).out) = q := by
      funext i
      exact Quotient.out_eq' (q i)
    change (externalTensorFamily ρ) (fun i => rightCosetFactor (H i) (q i).out)
      (F (fun i => rightCoset (H i) (q i).out)) = F q
    rw [hf, hq, map_one]
    simp only [Module.End.one_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Finite I] [∀ i, Finite (G i)]

/-- The coset-coordinate linear equivalence for coinduction on a finite
product of finite groups. -/
def familyCoindTensorLinearEquiv :
    (⨂[k] i, InducedSpace (H i) (ρ i)) ≃ₗ[k]
      Representation.coindV (MonoidHom.piMap (fun i => (H i).subtype))
        (externalTensorFamily ρ) :=
  ((PiTensorProduct.congr (fun i => inducedSpaceCosetEquiv (H i) (ρ i))).trans
    (tensorFamilyFunctionsEquiv k (fun i => RightCosets (H i)) V)).trans
      (familyProductCoindCosetEquiv H ρ).symm

/-- On a pure tensor of induced functions, the coinduction equivalence
evaluates each factor at the corresponding group element. -/
theorem familyCoindTensorLinearEquiv_tprod (f : ∀ i, InducedSpace (H i) (ρ i))
    (x : ∀ i, G i) :
    (familyCoindTensorLinearEquiv H ρ (PiTensorProduct.tprod k f)).val x =
      PiTensorProduct.tprod k (fun i => (f i).val (x i)) := by
  change (externalTensorFamily ρ) (fun i => rightCosetFactor (H i) (x i))
    ((tensorFamilyFunctionsEquiv k (fun i => RightCosets (H i)) V)
      ((PiTensorProduct.congr (fun i => inducedSpaceCosetEquiv (H i) (ρ i)))
        (PiTensorProduct.tprod k f)) (fun i => rightCoset (H i) (x i))) = _
  rw [PiTensorProduct.congr_tprod, tensorFamilyFunctionsEquiv_tprod]
  change PiTensorProduct.map (fun i => ρ i (rightCosetFactor (H i) (x i)))
      (PiTensorProduct.tprod k (fun i => (f i).val (rightCoset (H i) (x i)).out)) = _
  rw [PiTensorProduct.map_tprod]
  congr 1
  funext i
  have hf := (f i).property (rightCosetFactor (H i) (x i)) (rightCoset (H i) (x i)).out
  simpa [rightCosetFactor] using hf.symm

/-- Coinduction from a finite product of subgroups commutes with external
tensor families over any coefficient field. -/
def coindTensorFamilyEquivModular :
    (externalTensorFamily (fun i => induced (H i) (ρ i))).Equiv
      (Representation.coind (MonoidHom.piMap (fun i => (H i).subtype))
        (externalTensorFamily ρ)) := by
  refine Representation.Equiv.mk (familyCoindTensorLinearEquiv H ρ) ?_
  intro g
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  change (familyCoindTensorLinearEquiv H ρ
    (PiTensorProduct.map (fun i => induced (H i) (ρ i) (g i))
      (PiTensorProduct.tprod k f))).val x =
    (familyCoindTensorLinearEquiv H ρ (PiTensorProduct.tprod k f)).val (x * g)
  rw [PiTensorProduct.map_tprod, familyCoindTensorLinearEquiv_tprod,
    familyCoindTensorLinearEquiv_tprod]
  rfl

end FiniteGeneralLinear
