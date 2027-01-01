module

public import FiniteGeneralLinear.FiniteGroup.Induction.Induction

/-! # Pointwise maps between induction models with nested covariance groups

## References

- Related covariance of induced functions: Carmon2023, §2.1, Theorem
2.5; §3.1, Propositions
  3.2–3.4.
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {k G V W : Type*} [CommRing k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (H K : Subgroup G) (hKH : K ≤ H)
  (ρ : Representation k H V) (τ : Representation k K W)

/-- Apply a linear map to every value, restricting the covariance subgroup. -/
def inductionCovarianceMap (L : V →ₗ[k] W)
    (hL : ∀ a : K, ∀ v : V, L (ρ (Subgroup.inclusion hKH a) v) = τ a (L v)) :
    (induced H ρ).IntertwiningMap (induced K τ) where
  toLinearMap :=
    { toFun := fun f => ⟨fun g => L (f.val g), by
        intro a g
        change L (f.val (a.val * g)) = τ a (L (f.val g))
        have he := f.property (Subgroup.inclusion hKH a) g
        change f.val (a.val * g) = ρ (Subgroup.inclusion hKH a) (f.val g) at he
        rw [he, hL]⟩
      map_add' := by intro f g; apply Subtype.ext; funext x; exact L.map_add _ _
      map_smul' := by intro a f; apply Subtype.ext; funext x; exact L.map_smul _ _ }
  isIntertwining' _ := rfl

@[simp] theorem inductionCovarianceMap_apply (L : V →ₗ[k] W)
    (hL : ∀ a : K, ∀ v : V, L (ρ (Subgroup.inclusion hKH a) v) = τ a (L v))
    (f : InducedSpace H ρ) (g : G) :
    (inductionCovarianceMap H K hKH ρ τ L hL f).val g = L (f.val g) := rfl

/-- Evaluation at a specified group element, as a linear map. -/
def inducedEvaluation (g : G) : InducedSpace H ρ →ₗ[k] V :=
  (LinearMap.proj g).comp (InducedSpace H ρ).subtype

@[simp] theorem inducedEvaluation_apply (g : G) (f : InducedSpace H ρ) :
    inducedEvaluation H ρ g f = f.val g := rfl

/-- A central element in the inducing subgroup acts on the whole induced
representation by the scalar through which it acts on the inducing data.
The identity follows directly from the covariance of induced functions. -/
theorem induced_action_eq_smul_of_central (z : H) (hz : ∀ g : G, z.val * g = g * z.val)
    (c : k) (hρ : ρ z = c • 1) : induced H ρ z.val = c • 1 := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext g
  change f.val (g * z.val) = c • f.val g
  rw [← hz g]
  exact (f.property z g).trans (congrArg (fun A : Module.End k V => A (f.val g)) hρ)

end FiniteGeneralLinear
