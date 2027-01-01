module

public import FiniteGeneralLinear.FiniteGroup.TensorProducts.ProductFamilySubquotient
public import Mathlib.RepresentationTheory.Coinduced

/-!
# Restricting coinduction to a central subgroup of its source

Suppose a group maps into the inducing group and its image in the ambient
group is central. Evaluation of a coinduced function at any ambient group
element then intertwines this restricted action with the original
inducing action. Together, these evaluations are injective. For a finite
ambient group, every irreducible subquotient of the restricted coinduction
therefore occurs in the original inducing representation. This is valid
without semisimplicity and retains the actual central character.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G H C V W : Type*} [Field k] [Group G] [Group H] [Group C]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (φ : H →* G) (ψ : C →* H) (ρ : Representation k H V)
  (hcentral : ∀ c : C, ∀ g : G, φ (ψ c) * g = g * φ (ψ c))

/-- All point evaluations together embed the restricted coinduction
into copies of the original restricted inducing representation. -/
def coindCentralRestrictionEvaluation :
    Representation.IntertwiningMap
      ((Representation.coind φ ρ).comp (φ.comp ψ))
      (productFamilyRepresentation (fun _ : G => ρ.comp ψ)) where
  toLinearMap := (Representation.coindV φ ρ).subtype
  isIntertwining' c := by
    apply LinearMap.ext
    intro f
    funext g
    change f.val (g * φ (ψ c)) = ρ (ψ c) (f.val g)
    rw [← hcentral c g]
    exact f.property (ψ c) g

/-- Point evaluations determine a coinduced function. -/
theorem coindCentralRestrictionEvaluation_injective :
    Function.Injective (coindCentralRestrictionEvaluation φ ψ ρ hcentral) :=
  Subtype.val_injective

include hcentral in
/-- An irreducible subquotient after restriction to a central image
already occurs in the original inducing action on that group. -/
theorem irreducible_subquotient_coindCentralRestriction [Finite G]
    (π : Representation k C W) [Representation.IsIrreducible π]
    (hπ : IsSubquotient π ((Representation.coind φ ρ).comp (φ.comp ψ))) :
    IsSubquotient π (ρ.comp ψ) := by
  have he : IsSubrepresentation
      ((Representation.coind φ ρ).comp (φ.comp ψ))
      (productFamilyRepresentation (fun _ : G => ρ.comp ψ)) :=
    ⟨coindCentralRestrictionEvaluation φ ψ ρ hcentral,
      coindCentralRestrictionEvaluation_injective φ ψ ρ hcentral⟩
  obtain ⟨_, h⟩ := irreducible_subquotient_productFamily π
    (fun _ : G => ρ.comp ψ) (hπ.trans he.isSubquotient)
  exact h

end FiniteGeneralLinear
