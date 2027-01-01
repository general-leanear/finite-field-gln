module

public import FiniteGeneralLinear.FiniteGroup.Induction.InductionProperties

/-!
# Relabelling the source of induction
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k H K G V : Type*} [CommRing k] [Group H] [Group K] [Group G]
  [AddCommGroup V] [Module k V]

/-- Changing the parameterization of the inducing group leaves the induced functions unchanged. -/
def coindDomainEquiv (e : H ≃* K) (φ : K →* G) (ρ : Representation k K V) :
    (Representation.coind φ ρ).Equiv
      (Representation.coind (φ.comp e.toMonoidHom) (ρ.comp e.toMonoidHom)) :=
  Representation.Equiv.mk
    { toFun := fun f => ⟨f.val, fun h g => f.property (e h) g⟩
      invFun := fun f => ⟨f.val, fun a g => by
        simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
          MulEquiv.apply_symm_apply] using f.property (e.symm a) g⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (by intro g; ext f x; rfl)

/-- Relabel the inducing representation and the inducing homomorphism together. -/
def coindDomainTransport (e : H ≃* K) (φ : K →* G) (ρ : Representation k H V) :
    (Representation.coind (φ.comp e.toMonoidHom) ρ).Equiv
      (Representation.coind φ (ρ.comp e.symm.toMonoidHom)) :=
  Representation.Equiv.mk
    { toFun := fun f => ⟨f.val, fun a g => by
        have h := f.property (e.symm a) g
        change f.val (φ (e (e.symm a)) * g) = ρ (e.symm a) (f.val g) at h
        change f.val (φ a * g) = ρ (e.symm a) (f.val g)
        simpa only [e.apply_symm_apply] using h⟩
      invFun := fun f => ⟨f.val, fun a g => by
        have h := f.property (e a) g
        change f.val (φ (e a) * g) = ρ (e.symm (e a)) (f.val g) at h
        change f.val (φ (e a) * g) = ρ a (f.val g)
        simpa only [e.symm_apply_apply] using h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (by intro g; ext f x; rfl)

/-- Coinduction along a group isomorphism is transport in the opposite direction. -/
def coindOfEquiv (e : H ≃* G) (ρ : Representation k H V) :
    (Representation.coind e.toMonoidHom ρ).Equiv (ρ.comp e.symm.toMonoidHom) :=
  Representation.Equiv.mk
    { toFun := fun f => f.val 1
      invFun := fun v => ⟨fun g => ρ (e.symm g) v, by
        intro h g
        simp only [MulEquiv.coe_toMonoidHom, map_mul, MulEquiv.symm_apply_apply,
          Module.End.mul_apply]⟩
      left_inv := by
        intro f
        ext g
        have h := f.property (e.symm g) 1
        simpa using h.symm
      right_inv := by intro v; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (by
      intro g
      ext f
      change f.val (1 * g) = ρ (e.symm g) (f.val 1)
      simpa using f.property (e.symm g) 1)

/-- Induction from the full subgroup recovers the original representation. -/
def inducedTopEquiv (ρ : Representation k G V) :
    (induced (⊤ : Subgroup G) (ρ.comp (⊤ : Subgroup G).subtype)).Equiv ρ := by
  let e := coindOfEquiv (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G)
    (ρ.comp (⊤ : Subgroup G).subtype)
  have he : (ρ.comp (⊤ : Subgroup G).subtype).comp
      (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).symm.toMonoidHom = ρ := by
    apply MonoidHom.ext
    intro g
    rfl
  rw [he] at e
  exact e

end FiniteGeneralLinear
