module

public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorProduct

/-! # Restriction and external tensor products of intertwining maps -/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G H V V' W W' : Type*} [CommRing k] [Group G] [Group H]
  [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
  [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']

/-- Restriction of an intertwiner along a homomorphism of acting groups. -/
def intertwinerComp (φ : H →* G) {ρ : Representation k G V} {ρ' : Representation k G V'}
    (A : ρ.IntertwiningMap ρ') :
    Representation.IntertwiningMap (ρ.comp φ) (ρ'.comp φ) where
  toLinearMap := A.toLinearMap
  isIntertwining' h := A.isIntertwining' (φ h)

/-- The tensor product of intertwiners for independent groups. -/
def externalTensorMap {ρ : Representation k G V} {ρ' : Representation k G V'}
    {τ : Representation k H W} {τ' : Representation k H W'}
    (A : ρ.IntertwiningMap ρ') (B : τ.IntertwiningMap τ') :
    (externalTensor ρ τ).IntertwiningMap (externalTensor ρ' τ') :=
  (intertwinerComp (MonoidHom.fst G H) A).tensor
    (intertwinerComp (MonoidHom.snd G H) B)

end FiniteGeneralLinear
