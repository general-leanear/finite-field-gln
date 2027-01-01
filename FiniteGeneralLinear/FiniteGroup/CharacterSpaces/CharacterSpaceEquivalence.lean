module

public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterSpaces
public import FiniteGeneralLinear.FiniteGroup.Representations.RepresentationEquivalences

/-! # Transporting character eigenspaces along representation equivalences -/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- An equivalence of representations restricts to every character eigenspace. -/
def characterSpaceEquiv {ρ : Representation k G V} {σ : Representation k G W}
    (e : ρ.Equiv σ) (χ : Character k G) : characterSpace ρ χ ≃ₗ[k] characterSpace σ χ :=
  LinearEquiv.ofBijective (characterSpaceMap e.toIntertwiningMap χ) ⟨
    characterSpaceMap_injective _ χ e.injective, fun w =>
      ⟨characterSpaceMap e.symm.toIntertwiningMap χ w, Subtype.ext (e.apply_symm_apply w.val)⟩⟩

end FiniteGeneralLinear
