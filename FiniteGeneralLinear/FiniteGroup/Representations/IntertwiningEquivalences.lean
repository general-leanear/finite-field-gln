module

public import FiniteGeneralLinear.FiniteGroup.Representations.RepresentationEquivalences

/-! # Changing the source and target of a space of intertwining maps -/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V V' W W' : Type*} [CommSemiring k] [Monoid G]
  [AddCommMonoid V] [Module k V] [AddCommMonoid V'] [Module k V']
  [AddCommMonoid W] [Module k W] [AddCommMonoid W'] [Module k W']

/-- Conjugating an intertwiner by equivalences of its source and target. -/
def intertwiningCongr
    {ρ : Representation k G V} {ρ' : Representation k G V'}
    {σ : Representation k G W} {σ' : Representation k G W'}
    (e : ρ.Equiv ρ') (f : σ.Equiv σ') :
    ρ.IntertwiningMap σ ≃ₗ[k] ρ'.IntertwiningMap σ' where
  toFun A := f.toIntertwiningMap.comp (A.comp e.symm.toIntertwiningMap)
  invFun A := f.symm.toIntertwiningMap.comp (A.comp e.toIntertwiningMap)
  left_inv A := by ext v; simp
  right_inv A := by ext v; simp
  map_add' := by intros; ext v; simp
  map_smul' := by intros; ext v; simp

end FiniteGeneralLinear
