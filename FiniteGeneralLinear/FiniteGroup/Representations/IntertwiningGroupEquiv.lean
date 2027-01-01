module

public import FiniteGeneralLinear.FiniteGroup.Representations.RepresentationEquivalences

/-! # Relabeling the group in an intertwining space -/

@[expose] public section

namespace FiniteGeneralLinear

variable {k G H V W : Type*} [CommRing k] [Group G] [Group H]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Move a group identification from the target to the source. -/
def intertwiningTargetCompEquiv (e : G ≃* H)
    (π : Representation k G V) (σ : Representation k H W) :
    π.IntertwiningMap (σ.comp e.toMonoidHom) ≃ₗ[k]
      Representation.IntertwiningMap (π.comp e.symm.toMonoidHom) σ where
  toFun A := ⟨A.toLinearMap, fun h => by
    have he := A.isIntertwining' (e.symm h)
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply] using he⟩
  invFun A := ⟨A.toLinearMap, fun g => by
    have he := A.isIntertwining' (e g)
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply] using he⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end FiniteGeneralLinear
