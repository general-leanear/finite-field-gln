module

public import FiniteGeneralLinear.FiniteGroup.TensorProducts.ExternalTensorIrreducible
public import FiniteGeneralLinear.FiniteGroup.TensorFamilies.TensorFamilySplit
public import FiniteGeneralLinear.FiniteGroup.Representations.RepresentationEquivalences
public import FiniteGeneralLinear.FiniteGroup.Representations.ScalarRepresentations
public import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-!
# Irreducibility of an external tensor family

Split one factor from the family, use irreducibility of the binary external
tensor product, and proceed by induction on the number of factors. The
empty tensor family is a one-dimensional representation. This argument works
over an algebraically closed field in every characteristic.
-/

@[expose] public section

open scoped TensorProduct

noncomputable section

namespace FiniteGeneralLinear

universe u v w z

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- A finite external tensor family of irreducibles is irreducible, including
the empty family and modular coefficient characteristic. -/
theorem externalTensorFamily_irreducible {I : Type v} [Finite I]
    {G : I → Type w} {V : I → Type z} [∀ i, Group (G i)] [∀ i, AddCommGroup (V i)]
    [∀ i, Module k (V i)] [∀ i, Module.Finite k (V i)]
    (ρ : ∀ i, Representation k (G i) (V i)) [∀ i, Representation.IsIrreducible (ρ i)] :
    Representation.IsIrreducible (externalTensorFamily ρ) := by
  classical
  let := Fintype.ofFinite I
  have main (n : ℕ) : ∀ (J : Type v) [Fintype J] (H : J → Type w) (X : J → Type z)
      [∀ j, Group (H j)] [∀ j, AddCommGroup (X j)] [∀ j, Module k (X j)]
      [∀ j, Module.Finite k (X j)] (σ : ∀ j, Representation k (H j) (X j))
      [∀ j, Representation.IsIrreducible (σ j)],
      Fintype.card J = n → Representation.IsIrreducible (externalTensorFamily σ) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro J _ H X _ _ _ _ σ _ hn
      by_cases hJ : Nonempty J
      · let j₀ : J := Classical.choice hJ
        let J₀ := ({j₀}ᶜ : Set J)
        have hlt : Fintype.card J₀ < n := by
          rw [← hn]
          exact Fintype.card_subtype_lt (x := j₀) (by simp [J₀])
        let : Representation.IsIrreducible (externalTensorFamily (fun j : J₀ => σ j)) :=
          ih (Fintype.card J₀) hlt J₀ (fun j => H j) (fun j => X j) _ rfl
        let r := externalTensor (externalTensorFamily (fun j : J₀ => σ j)) (σ j₀)
        let : Representation.IsIrreducible r := externalTensor_irreducible _ _
        let e := piTailHeadGroup (G := H) j₀
        have hr : Representation.IsIrreducible (r.comp e.toMonoidHom) :=
          (irreducible_comp_groupEquiv_iff e r).mp inferInstance
        exact (irreducible_equiv_iff (externalTensorFamilySplitEquiv σ j₀)).mpr hr
      · let : IsEmpty J := not_nonempty_iff.mp hJ
        let e := transportRepresentationEquiv (externalTensorFamily σ)
          (PiTensorProduct.isEmptyEquiv J)
        exact (irreducible_equiv_iff e).mpr inferInstance
  exact main (Fintype.card I) I G V ρ rfl

end FiniteGeneralLinear
