module

public import FiniteGeneralLinear.Whittaker.Patterns.PatternRoots

/-! # The elementary commutator in Carmon's root exchange

The three vertices are distinct. The new root `(v,u)` and old root `(u,w)`
commute up to the root `(v,w)`. In the application `v,w` are consecutive
internal coordinates of the same block, so the character evaluates this
commutator by the nondegenerate scalar pairing.

## References

- Related root-subgroup commutation: Carmon2023, §4.1, root
subgroups and pattern subgroups.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.RootPattern

variable {F : Type*} [Field F] {n : ℕ}

@[simp] theorem rootUnit_inv (i j : Fin n) (hne : i ≠ j) (t : F) :
    (rootUnit i j hne t)⁻¹ = rootUnit i j hne (-t) := by
  apply Units.ext
  rfl

/-- The displayed three-root multiplication, with the scalar product in order. -/
theorem rootUnit_chain (v u w : Fin n) (hvu : v ≠ u) (huw : u ≠ w) (hvw : v ≠ w)
    (t s : F) :
    rootUnit v u hvu t * rootUnit u w huw s =
      rootUnit u w huw s * rootUnit v u hvu t * rootUnit v w hvw (t * s) := by
  apply Units.ext
  change (1 + Matrix.single v u t) * (1 + Matrix.single u w s) =
    (1 + Matrix.single u w s) * (1 + Matrix.single v u t) * (1 + Matrix.single v w (t * s))
  simp [Matrix.add_mul, Matrix.mul_add, Ne.symm hvu, Ne.symm hvw,
    add_comm, add_left_comm, add_assoc]

/-- The commutator convention used by `rootExchangeJacquet` contributes
the negative of the source's scalar product. Nondegeneracy is unchanged.
-/
theorem rootUnit_commutator_chain (v u w : Fin n)
    (hvu : v ≠ u) (huw : u ≠ w) (hvw : v ≠ w) (t s : F) :
    (rootUnit u w huw s)⁻¹ * (rootUnit v u hvu t)⁻¹ *
        rootUnit u w huw s * rootUnit v u hvu t =
      rootUnit v w hvw (-(t * s)) := by
  calc
    _ = (rootUnit v u hvu t * rootUnit u w huw s)⁻¹ *
        (rootUnit u w huw s * rootUnit v u hvu t) := by group
    _ = (rootUnit u w huw s * rootUnit v u hvu t * rootUnit v w hvw (t * s))⁻¹ *
        (rootUnit u w huw s * rootUnit v u hvu t) := by rw [rootUnit_chain]
    _ = (rootUnit v w hvw (t * s))⁻¹ := by group
    _ = _ := rootUnit_inv v w hvw (t * s)

theorem rootSum_rootUnit (S : Finset (Fin n × Fin n))
    (hS : ∀ p ∈ S, p.1 ≠ p.2) (i j : Fin n) (hne : i ≠ j) (t : F) :
    rootSum S (rootUnit i j hne t).val = if (i, j) ∈ S then t else 0 := by
  classical
  have he (p : Fin n × Fin n) (hp : p ∈ S) :
      (rootUnit i j hne t).val p.1 p.2 = if p = (i, j) then t else 0 := by
    rw [rootUnit_entry, ite_eq_right (hS p hp), zero_add]
    simp [Prod.ext_iff, eq_comm]
  unfold rootSum
  rw [Finset.sum_congr rfl he]
  simp

end FiniteGeneralLinear.RootPattern
