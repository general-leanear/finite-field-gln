module

public import FiniteGeneralLinear.FiniteGroup.TensorProducts.ProductFamilySubquotient
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorFirstFactor
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.InductionTrivialTensor

/-!
# First-factor subquotients of induction on a product group

Suppose a subgroup of `G × H` contains a given subgroup of the first
factor. Evaluating an induced function at each second coordinate embeds
its restriction to `G` into copies of induction from that first subgroup.
When `H` is finite, every irreducible subquotient therefore occurs in the
first-factor induction. Contracting an external tensor product gives the
corresponding statement for its first irreducible factor.

Only injections, surjections, and finite products are used. In particular,
the argument does not assume semisimplicity in the coefficient field.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G H V : Type*} [Field k] [Group G] [Group H]
  [AddCommGroup V] [Module k V]
  (L : Subgroup (G × H)) (K : Subgroup G) (ι : K →* L)
  (hι : ∀ a : K, (ι a).val = (a.val, 1)) (τ : Representation k L V)

/-- Evaluate a function induced on a product group at each second
coordinate, retaining its first-subgroup covariance. -/
def inducedFirstFactorEvaluation :
    Representation.IntertwiningMap ((induced L τ).comp (MonoidHom.inl G H))
      (productFamilyRepresentation (fun _ : H => induced K (τ.comp ι))) where
  toLinearMap := {
    toFun := fun f h => ⟨fun g => f.val (g, h), by
      intro a g
      change f.val (a.val * g, h) = τ (ι a) (f.val (g, h))
      have he := f.property (ι a) (g, h)
      change f.val ((ι a).val * (g, h)) = _ at he
      rw [hι] at he
      simpa only [Prod.mul_def, one_mul] using he⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    funext h
    apply Subtype.ext
    funext x
    change f.val (x * g, h * 1) = f.val (x * g, h)
    rw [mul_one]

/-- All second-coordinate evaluations together determine an induced
function, so the first-factor evaluation map is injective. -/
theorem inducedFirstFactorEvaluation_injective :
    Function.Injective (inducedFirstFactorEvaluation L K ι hι τ) := by
  intro f f' he
  apply Subtype.ext
  funext x
  exact congrArg (fun t => (t x.2).val x.1) he

variable {U : Type*} [AddCommGroup U] [Module k U]
  (π : Representation k G U) [Representation.IsIrreducible π]

include hι

/-- An irreducible subquotient of the restriction of a product-group
induction already occurs in induction from its first subgroup. -/
theorem firstFactor_subquotient_of_induced [Finite H]
    (hπ : IsSubquotient π ((induced L τ).comp (MonoidHom.inl G H))) :
    IsSubquotient π (induced K (τ.comp ι)) := by
  have he : IsSubrepresentation ((induced L τ).comp (MonoidHom.inl G H))
      (productFamilyRepresentation (fun _ : H => induced K (τ.comp ι))) :=
    ⟨inducedFirstFactorEvaluation L K ι hι τ,
      inducedFirstFactorEvaluation_injective L K ι hι τ⟩
  obtain ⟨_, hf⟩ := irreducible_subquotient_productFamily π
    (fun _ : H => induced K (τ.comp ι)) (hπ.trans he.isSubquotient)
  exact hf

variable {W : Type*} [AddCommGroup W] [Module k W] [Nontrivial W]

/-- A tensor-product subquotient of induction on `G × H` forces its first
irreducible factor into the corresponding first-factor induction. -/
theorem externalTensor_firstFactor_subquotient_of_induced [Finite H]
    (σ : Representation k H W) (hπ : IsSubquotient (externalTensor π σ) (induced L τ)) :
    IsSubquotient π (induced K (τ.comp ι)) := by
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one k hw
  have hℓne : ℓ ≠ 0 := by
    intro hz
    rw [hz] at hℓ
    exact one_ne_zero hℓ.symm
  have hfirst := IsSubquotient.of_surjective (externalTensorFirstEvaluation π σ ℓ)
    (externalTensorFirstEvaluation_surjective π σ ℓ hℓne)
  exact firstFactor_subquotient_of_induced L K ι hι τ π
    (hfirst.trans (hπ.comp (MonoidHom.inl G H)))

variable {T Z Y : Type*} [AddCommGroup T] [Module k T]
  [AddCommGroup Z] [Module k Z] [AddCommGroup Y] [Module k Y] [Module.Finite k Y]

/-- Retain the first irreducible factor through an explicit induction
equivalence and remove a trivial inducing tensor factor. Keeping the
equivalences abstract avoids expanding concrete Mackey invariant spaces
when these two subquotient arguments are assembled. -/
theorem externalTensor_firstFactor_subquotient_of_inductionEquiv [Finite H]
    (σ : Representation k H W) (ρ : Representation k (G × H) T)
    (θ : Representation k K Z)
    (e : Representation.Equiv ρ (induced L τ))
    (efirst : Representation.Equiv (τ.comp ι)
      (Representation.tprod θ (Representation.trivial k K Y)))
    (hπ : IsSubquotient (externalTensor π σ) ρ) :
    IsSubquotient π (induced K θ) := by
  have hInd := hπ.trans (IsSubrepresentation.of_equiv e).isSubquotient
  have hfirst := externalTensor_firstFactor_subquotient_of_induced
    L K ι hι τ π σ hInd
  have he := (IsSubrepresentation.of_equiv efirst).coind K.subtype
  exact irreducible_subquotient_induced_trivialTensor K θ π (hfirst.trans he.isSubquotient)

end FiniteGeneralLinear
