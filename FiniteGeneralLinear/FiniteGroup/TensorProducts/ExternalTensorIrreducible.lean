module

public import FiniteGeneralLinear.FiniteGroup.Representations.IrreducibleActionDensity
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorProduct
public import FiniteGeneralLinear.FiniteGroup.Constituents.Constituents
public import FiniteGeneralLinear.LinearAlgebra.TensorNonvanishing
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RepresentationTheory.Submodule

/-!
# Irreducibility of an external tensor product

Over an algebraically closed field, the external tensor product of two
irreducible representations is irreducible when the first factor is
finite-dimensional. The proof uses the density of its group-algebra action
to isolate a tensor coefficient, then irreducibility of the second factor.
It applies in every characteristic, without assuming either group finite.
-/

@[expose] public section

open scoped MonoidAlgebra TensorProduct

noncomputable section

namespace FiniteGeneralLinear

variable {k G H V W : Type*} [Field k] [Group G] [Group H]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The first group algebra acts on the first tensor factor. -/
private theorem externalTensor_left_algebra (ρ : Representation k G V) (τ : Representation k H W)
    (a : k[G]) :
    Representation.asAlgebraHom ((externalTensor ρ τ).comp (MonoidHom.inl G H)) a =
      TensorProduct.map (ρ.asAlgebraHom a) LinearMap.id := by
  apply TensorProduct.ext
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  change Representation.asAlgebraHom ((externalTensor ρ τ).comp (MonoidHom.inl G H)) a
      (x ⊗ₜ[k] y) = TensorProduct.map (ρ.asAlgebraHom a) LinearMap.id (x ⊗ₜ[k] y)
  simp [Representation.asAlgebraHom_def, MonoidAlgebra.lift_apply,
    externalTensor, Representation.tprod, Finsupp.sum, TensorProduct.sum_tmul,
    TensorProduct.smul_tmul']

variable [IsAlgClosed k] [Module.Finite k V]

/-- A subrepresentation is stable under every endomorphism of the first
tensor factor. -/
private theorem externalTensor_left_map_mem (ρ : Representation k G V) (τ : Representation k H W)
    [Representation.IsIrreducible ρ] (S : Subrepresentation (externalTensor ρ τ))
    (T : Module.End k V) (z : V ⊗[k] W) (hz : z ∈ S.toSubmodule) :
    TensorProduct.map T LinearMap.id z ∈ S.toSubmodule := by
  obtain ⟨a, ha⟩ := irreducible_action_algebra_surjective ρ T
  rw [← ha, ← externalTensor_left_algebra ρ τ]
  let ρ' : Representation k G (V ⊗[k] W) :=
    (externalTensor ρ τ).comp (MonoidHom.inl G H)
  have hs : ∀ g : G, ∀ v ∈ S.toSubmodule, ρ' g v ∈ S.toSubmodule := by
    intro g v hv
    exact S.apply_mem_toSubmodule (g, 1) hv
  exact Representation.asAlgebraHom_mem_of_forall_mem ρ' S.toSubmodule hs z hz a

/-- A nonzero subrepresentation contains a nonzero coefficient paired with
any prescribed vector in the first factor. -/
private theorem externalTensor_contains_pure (ρ : Representation k G V) (τ : Representation k H W)
    [Representation.IsIrreducible ρ] (S : Subrepresentation (externalTensor ρ τ))
    (hS : S ≠ ⊥) (v : V) : ∃ w : W, w ≠ 0 ∧ v ⊗ₜ[k] w ∈ S.toSubmodule := by
  classical
  have hs : S.toSubmodule ≠ ⊥ := by
    intro h
    apply hS
    apply Subrepresentation.toSubmodule_injective
    exact h
  obtain ⟨z, hz, hzn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs
  let b := Module.finBasis k V
  obtain ⟨c, hc⟩ := TensorProduct.eq_repr_basis_left b z
  have hcn : c ≠ 0 := by
    intro h
    subst c
    simp at hc
    exact hzn hc.symm
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hcn
  have hi' : c i ≠ 0 := by simpa using hi
  let T := (LinearMap.toSpanSingleton k V v).comp (b.coord i)
  have hp := externalTensor_left_map_mem ρ τ S T z hz
  refine ⟨c i, hi', ?_⟩
  have hmap : TensorProduct.map T LinearMap.id z = v ⊗ₜ[k] c i := by
    rw [← hc]
    simp only [Finsupp.sum, map_sum, TensorProduct.map_tmul, LinearMap.id_apply,
      T, LinearMap.comp_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      LinearMap.toSpanSingleton_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hnot
      exact (hnot (Finsupp.mem_support_iff.mpr hi')).elim
  rw [hmap] at hp
  exact hp

/-- External tensor products preserve irreducibility over an algebraically
closed field, in arbitrary characteristic. -/
theorem externalTensor_irreducible (ρ : Representation k G V) (τ : Representation k H W)
    [Representation.IsIrreducible ρ] [Representation.IsIrreducible τ] :
    Representation.IsIrreducible (externalTensor ρ τ) := by
  let : Nontrivial V := irreducible_nontrivial ρ
  let : Nontrivial W := irreducible_nontrivial τ
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  let : Nontrivial (V ⊗[k] W) := ⟨⟨v ⊗ₜ[k] w, 0, pureTensor_ne_zero hv hw⟩⟩
  let : Nontrivial (Subrepresentation (externalTensor ρ τ)) := ⟨⟨⊥, ⊤, by
    intro he
    have hmem : v ⊗ₜ[k] w ∈ (⊥ : Subrepresentation (externalTensor ρ τ)).toSubmodule := by
      rw [he]
      trivial
    change v ⊗ₜ[k] w ∈ (⊥ : Submodule k (V ⊗[k] W)) at hmem
    exact pureTensor_ne_zero hv hw (by simpa using hmem)⟩⟩
  apply IsSimpleOrder.of_forall_eq_top
  intro S hS
  have hall : ∀ z : V ⊗[k] W, z ∈ S.toSubmodule := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => exact S.toSubmodule.add_mem hx hy
    | tmul x y =>
      obtain ⟨y₀, hy₀, hyS⟩ := externalTensor_contains_pure ρ τ S hS x
      let T : Subrepresentation τ := {
        toSubmodule := S.toSubmodule.comap ((TensorProduct.mk k V W) x)
        apply_mem_toSubmodule h := by
          intro y hy
          change x ⊗ₜ[k] τ h y ∈ S.toSubmodule
          have hh := S.apply_mem_toSubmodule (1, h) hy
          simpa [externalTensor, Representation.tprod] using hh }
      have hT : T ≠ ⊥ := by
        intro h
        have hy : y₀ ∈ (⊥ : Subrepresentation τ).toSubmodule := by
          rw [← h]
          exact hyS
        change y₀ ∈ (⊥ : Submodule k W) at hy
        exact hy₀ (by simpa using hy)
      have htop : T = ⊤ := (eq_bot_or_eq_top T).resolve_left hT
      have hy : y ∈ T.toSubmodule := by rw [htop]; trivial
      exact hy
  apply top_unique
  intro z _
  exact hall z

end FiniteGeneralLinear
