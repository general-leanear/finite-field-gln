module

public import FiniteGeneralLinear.FiniteGroup.Induction.InductionRelabeling
public import FiniteGeneralLinear.FiniteGroup.Representations.EquivalencePullback

/-!
# Transporting induction through an ambient group equivalence

Pulling induced functions through an ambient group equivalence transports
their covariance and right-translation action. Combining this with the
existing relabeling of the inducing group identifies induction from two
subgroups under compatible ambient and subgroup equivalences.
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {k H G G' V : Type*} [CommRing k] [Group H] [Group G] [Group G']
  [AddCommGroup V] [Module k V]

/-- Changing ambient group coordinates transports coinduction by pulling
back the argument of every equivariant function. -/
def coindAmbientEquiv (e : G ≃* G') (φ : H →* G) (ρ : Representation k H V) :
    Representation.Equiv (Representation.coind φ ρ)
      ((Representation.coind (e.toMonoidHom.comp φ) ρ).comp e.toMonoidHom) :=
  Representation.Equiv.mk
    { toFun := fun f => ⟨fun g => f.val (e.symm g), by
        intro h g
        change f.val (e.symm (e (φ h) * g)) = ρ h (f.val (e.symm g))
        rw [map_mul, e.symm_apply_apply]
        exact f.property h (e.symm g)⟩
      invFun := fun f => ⟨fun g => f.val (e g), by
        intro h g
        change f.val (e (φ h * g)) = ρ h (f.val (e g))
        rw [map_mul]
        exact f.property h (e g)⟩
      left_inv := by intro f; ext g; exact congrArg f.val (e.symm_apply_apply g)
      right_inv := by intro f; ext g; exact congrArg f.val (e.apply_symm_apply g)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    (by
      intro g
      ext f x
      change f.val (e.symm x * g) = f.val (e.symm (x * e g))
      rw [map_mul, e.symm_apply_apply])

/-- Compatible ambient and subgroup equivalences transport an arbitrary
inducing representation, with no assumption on its constituents. -/
def inducedGroupTransport (e : G ≃* G') (K : Subgroup G) (L : Subgroup G')
    (d : K ≃* L) (hd : ∀ h : K, (d h).val = e h.val) (ρ : Representation k K V) :
    Representation.Equiv (induced K ρ)
      ((induced L (ρ.comp d.symm.toMonoidHom)).comp e.toMonoidHom) := by
  have he : e.toMonoidHom.comp K.subtype = L.subtype.comp d.toMonoidHom :=
    MonoidHom.ext (fun h => (hd h).symm)
  let v : Representation.Equiv (Representation.coind (e.toMonoidHom.comp K.subtype) ρ)
      (induced L (ρ.comp d.symm.toMonoidHom)) := by
    rw [he]
    exact coindDomainTransport d L.subtype ρ
  exact (coindAmbientEquiv e K.subtype ρ).trans (representationCompEquiv e.toMonoidHom v)

end FiniteGeneralLinear
