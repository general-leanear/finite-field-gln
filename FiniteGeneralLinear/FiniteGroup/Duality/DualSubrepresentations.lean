module

public import FiniteGeneralLinear.FiniteGroup.Constituents.SubrepresentationFunctors

/-! # Duality preserves finite-group subrepresentations

Dualizing an intertwiner reverses its direction. In characteristic zero,
an embedding has an equivariant retraction; its dual is the required
embedding between the contragredient representations.

## References

- Related duality for subrepresentations: Carmon2023, §2.1, Theorems
2.5–2.7.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {K G V W : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {ρ : Representation K G V} {σ : Representation K G W}

/-- The contravariant map on dual representations induced by an intertwining map. -/
def intertwiningDualMap (A : ρ.IntertwiningMap σ) : σ.dual.IntertwiningMap ρ.dual where
  toLinearMap := LinearMap.dualMap A.toLinearMap
  isIntertwining' g := by
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro v
    change φ (σ g⁻¹ (A v)) = φ (A (ρ g⁻¹ v))
    rw [Representation.IntertwiningMap.isIntertwining _ _ A g⁻¹ v]

/-- Taking duals preserves the subrepresentation relation for finite groups in characteristic
zero. -/
theorem IsSubrepresentation.dual [Finite G] [CharZero K]
    (he : IsSubrepresentation ρ σ) : IsSubrepresentation ρ.dual σ.dual := by
  obtain ⟨A, hA⟩ := he
  obtain ⟨B, hB⟩ := exists_intertwining_retraction ρ σ A hA
  refine ⟨intertwiningDualMap B, ?_⟩
  intro φ ψ hφψ
  apply LinearMap.ext
  intro v
  have hval := congrArg (fun L : Module.Dual K W => L (A v)) hφψ
  change φ (B (A v)) = ψ (B (A v)) at hval
  have hba : B (A v) = v :=
    congrArg (fun L : ρ.IntertwiningMap ρ => L v) hB
  simpa only [hba] using hval

end FiniteGeneralLinear
