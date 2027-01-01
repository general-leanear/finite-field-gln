module

public import FiniteGeneralLinear.FiniteGroup.TensorProducts.ProductFamilySubquotient
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorFirstFactor

/-!
# Removing a trivial tensor factor from an induced subquotient

Contracting a trivial tensor factor against its basis coordinates embeds
an induced representation into copies of the induction without that
factor. If the trivial factor is finite dimensional, an irreducible
subquotient occurs in one of those copies. This retains the actual
inducing representation and works in every coefficient characteristic.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Contraction of a trivial tensor factor is equivariant. -/
def trivialTensorEvaluation (ρ : Representation k G V) (ℓ : W →ₗ[k] k) :
    (Representation.tprod ρ (Representation.trivial k G W)).IntertwiningMap ρ :=
  externalTensorFirstEvaluation ρ (Representation.trivial k Unit W) ℓ

variable (K : Subgroup G) (ρ : Representation k K V) {I : Type*} (b : Module.Basis I k W)

/-- Apply every basis contraction pointwise to an induced function. -/
def inducedTrivialTensorEvaluation :
    (induced K (Representation.tprod ρ (Representation.trivial k K W))).IntertwiningMap
      (productFamilyRepresentation (fun _ : I => induced K ρ)) where
  toLinearMap := LinearMap.pi (fun i =>
    (Representation.coindMap K.subtype (trivialTensorEvaluation ρ (b.coord i))).toLinearMap)
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    funext i
    exact congrArg (fun T => T f) ((Representation.coindMap K.subtype
      (trivialTensorEvaluation ρ (b.coord i))).isIntertwining' g)

/-- Basis contractions separate tensor values and hence induced functions. -/
theorem inducedTrivialTensorEvaluation_injective :
    Function.Injective (inducedTrivialTensorEvaluation K ρ b) := by
  classical
  intro f f' he
  apply Subtype.ext
  funext g
  apply (TensorProduct.equivFinsuppOfBasisRight b).injective
  ext i
  rw [TensorProduct.equivFinsuppOfBasisRight_apply,
    TensorProduct.equivFinsuppOfBasisRight_apply]
  exact congrArg (fun t => (t i).val g) he

variable {U : Type*} [AddCommGroup U] [Module k U]

/-- A finite-dimensional trivial tensor factor contributes only repeated
copies, so it adds no irreducible subquotients to an induction. -/
theorem irreducible_subquotient_induced_trivialTensor [Module.Finite k W]
    (π : Representation k G U) [Representation.IsIrreducible π]
    (hπ : IsSubquotient π
      (induced K (Representation.tprod ρ (Representation.trivial k K W)))) :
    IsSubquotient π (induced K ρ) := by
  let b := Module.finBasis k W
  have he : IsSubrepresentation
      (induced K (Representation.tprod ρ (Representation.trivial k K W)))
      (productFamilyRepresentation (fun _ : Fin (Module.finrank k W) => induced K ρ)) :=
    ⟨inducedTrivialTensorEvaluation K ρ b, inducedTrivialTensorEvaluation_injective K ρ b⟩
  obtain ⟨_, hf⟩ := irreducible_subquotient_productFamily π
    (fun _ : Fin (Module.finrank k W) => induced K ρ) (hπ.trans he.isSubquotient)
  exact hf

end FiniteGeneralLinear
