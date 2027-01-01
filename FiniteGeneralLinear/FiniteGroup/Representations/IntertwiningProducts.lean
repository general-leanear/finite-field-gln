module

public import FiniteGeneralLinear.FiniteGroup.Representations.IntertwiningEquivalences

/-! # Intertwining maps into direct sums

## References

- Related product of intertwining spaces in Mackey theory:
Carmon2023, §2.1, Theorems 2.6–2.7;
  Theorem 3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G U V W : Type*} [Field k] [Group G]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- Maps into a binary direct sum are pairs of intertwining maps. -/
def intertwiningProdRight (ρ : Representation k G U)
    (σ : Representation k G V) (τ : Representation k G W) :
    ρ.IntertwiningMap (σ.prod τ) ≃ₗ[k] ρ.IntertwiningMap σ × ρ.IntertwiningMap τ where
  toFun A := ((Representation.IntertwiningMap.fst k σ τ).comp A,
    (Representation.IntertwiningMap.snd k σ τ).comp A)
  invFun A := A.1.prod A.2
  left_inv A := by ext v <;> rfl
  right_inv A := by apply Prod.ext <;> ext v <;> rfl
  map_add' := by intros; apply Prod.ext <;> ext v <;> rfl
  map_smul' := by intros; apply Prod.ext <;> ext v <;> rfl

/-- Intertwining into a direct sum adds the dimensions of the two intertwining spaces. -/
theorem finrank_intertwining_prod_right [Module.Finite k U] [Module.Finite k V]
    [Module.Finite k W] (ρ : Representation k G U)
    (σ : Representation k G V) (τ : Representation k G W) :
    Module.finrank k (ρ.IntertwiningMap (σ.prod τ)) =
      Module.finrank k (ρ.IntertwiningMap σ) + Module.finrank k (ρ.IntertwiningMap τ) := by
  rw [(intertwiningProdRight ρ σ τ).finrank_eq, Module.finrank_prod]

end FiniteGeneralLinear
