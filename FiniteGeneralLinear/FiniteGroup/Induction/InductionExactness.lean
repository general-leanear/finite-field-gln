module

public import FiniteGeneralLinear.FiniteGroup.Induction.InductionDimension

/-! # Exactness of induction in coset coordinates

No finiteness or characteristic assumption is needed for these statements:
the inducing homomorphism is the inclusion of a subgroup, and arbitrary
products of vector spaces preserve surjections.

## References

- Related exactness and decomposition of induction: Carmon2023,
§2.1, Theorems 2.5–2.7; Theorem
  3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V W U : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup U] [Module k U]
  (H : Subgroup G) {ρ : Representation k H V} {σ : Representation k H W}
  {τ : Representation k H U}

theorem inducedMap_injective (A : ρ.IntertwiningMap σ) (hA : Function.Injective A) :
    Function.Injective (Representation.coindMap H.subtype A) := by
  intro f g he
  apply Subtype.ext
  funext x
  exact hA (congrArg (fun f => f.val x) he)

@[simp] theorem inducedSpaceCosetEquiv_map (A : ρ.IntertwiningMap σ)
    (f : InducedSpace H ρ) (q : RightCosets H) :
    inducedSpaceCosetEquiv H σ (Representation.coindMap H.subtype A f) q =
      A (inducedSpaceCosetEquiv H ρ f q) := rfl

theorem inducedMap_surjective (A : ρ.IntertwiningMap σ) (hA : Function.Surjective A) :
    Function.Surjective (Representation.coindMap H.subtype A) := by
  intro f
  choose x hx using fun q : RightCosets H => hA (inducedSpaceCosetEquiv H σ f q)
  refine ⟨(inducedSpaceCosetEquiv H ρ).symm x, ?_⟩
  apply (inducedSpaceCosetEquiv H σ).injective
  funext q
  rw [inducedSpaceCosetEquiv_map, LinearEquiv.apply_symm_apply]
  exact hx q

/-- Induction carries an exact pair of equivariant maps to an exact pair. -/
theorem inducedMap_exact (A : ρ.IntertwiningMap σ) (B : σ.IntertwiningMap τ)
    (h : LinearMap.range A.toLinearMap = LinearMap.ker B.toLinearMap) :
    LinearMap.range (Representation.coindMap H.subtype A).toLinearMap =
      LinearMap.ker (Representation.coindMap H.subtype B).toLinearMap := by
  apply le_antisymm
  · rintro f ⟨g, rfl⟩
    apply Subtype.ext
    funext x
    exact (show A (g.val x) ∈ LinearMap.ker B.toLinearMap from
      h ▸ LinearMap.mem_range_self A.toLinearMap (g.val x))
  · intro f hf
    have he : ∀ q : RightCosets H, ∃ v, A v = inducedSpaceCosetEquiv H σ f q := by
      intro q
      apply LinearMap.mem_range.mp
      rw [h]
      exact congrArg (fun a => a.val q.out) hf
    choose x hx using he
    refine ⟨(inducedSpaceCosetEquiv H ρ).symm x, ?_⟩
    apply (inducedSpaceCosetEquiv H σ).injective
    funext q
    change inducedSpaceCosetEquiv H σ
      (Representation.coindMap H.subtype A ((inducedSpaceCosetEquiv H ρ).symm x)) q = _
    rw [inducedSpaceCosetEquiv_map, LinearEquiv.apply_symm_apply]
    exact hx q

end FiniteGeneralLinear
