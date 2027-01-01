module

public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.Averaging

/-!
# The averaging argument for root exchange (Lemma 2.3)

This is the linear-algebra form of root exchange: on the common `C,χ` eigenspace,
the actions of `X` and `Y` commute up to their commutator character. The pairing
is assumed nondegenerate on both sides. The averaging map itself, and its
bijectivity, are proved rather than included as assumptions.

## References

- Carmon2023, Lemma 2.3.
-/

@[expose] public section

namespace FiniteGeneralLinear

open scoped BigOperators

variable {k X Y V : Type*} [Field k]
  [Group X] [Group Y]
  [AddCommGroup V] [Module k V]

/-- The scalar commutator relation used in root exchange. -/
def CommutesUpTo (ρ : Representation k X V) (σ : Representation k Y V)
    (c : X →* Y →* kˣ) : Prop :=
  ∀ x y v, σ y (ρ x v) = (c x y : k) • ρ x (σ y v)

/-- Nondegeneracy of the commutator characters on the `X` side. -/
def LeftNondegenerate (c : X →* Y →* kˣ) : Prop :=
  ∀ x, x ≠ 1 → ∃ y, c x y ≠ 1

/-- Reverse the two groups and invert the commutator. -/
def reversePairing (c : X →* Y →* kˣ) : Y →* X →* kˣ where
  toFun y :=
    { toFun := fun x => (c x y)⁻¹
      map_one' := by simp
      map_mul' := by intros; simp [mul_comm] }
  map_one' := by ext; simp
  map_mul' := by intros; ext; simp [mul_comm]

theorem CommutesUpTo.reverse {ρ : Representation k X V} {σ : Representation k Y V}
    {c : X →* Y →* kˣ} (h : CommutesUpTo ρ σ c) :
    CommutesUpTo σ ρ (reversePairing c) := by
  intro y x v
  change ρ x (σ y v) = ((c x y)⁻¹ : kˣ).val • σ y (ρ x v)
  rw [h x y v]
  simp [smul_smul]

/-- The two averaging operators compose to a nonzero scalar on the fixed space. -/
theorem rootExchange_sum_comp [Fintype X] [Fintype Y]
    (ρ : Representation k X V) (σ : Representation k Y V)
    (c : X →* Y →* kˣ) (hc : CommutesUpTo ρ σ c) (hnd : LeftNondegenerate c)
    {v : V} (hv : v ∈ Representation.invariants σ) :
    sumAction σ (sumAction ρ v) = (Fintype.card Y : k) • v := by
  classical
  have hsum (x : X) : (∑ y, (c x y : k)) =
      if x = 1 then (Fintype.card Y : k) else 0 := by
    split_ifs with hx
    · subst x; simp
    · apply character_sum_eq_zero ((Units.coeHom k).comp (c x))
      obtain ⟨y, hy⟩ := hnd x hx
      exact ⟨y, fun h => hy (Units.ext h)⟩
  calc
    sumAction σ (sumAction ρ v) = ∑ y, ∑ x, σ y (ρ x v) := by
      simp only [sumAction_apply, map_sum]
      exact Finset.sum_comm
    _ = ∑ x, ∑ y, (c x y : k) • ρ x v := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      rw [hc x y v, hv y]
    _ = ∑ x, (∑ y, (c x y : k)) • ρ x v := by simp_rw [Finset.sum_smul]
    _ = (Fintype.card Y : k) • v := by simp [hsum]

/-- The map `T(v) = ∑ x, ρ(x)v` appearing in Lemma 2.3. -/
noncomputable def rootExchangeMap [Fintype X]
    (ρ : Representation k X V) (σ : Representation k Y V) :
    Representation.invariants σ →ₗ[k] Representation.invariants ρ :=
  (sumAction ρ).codRestrict _ (sumAction_mem_invariants ρ) ∘ₗ
    (Representation.invariants σ).subtype

@[simp]
theorem rootExchangeMap_apply [Fintype X]
    (ρ : Representation k X V) (σ : Representation k Y V)
    (v : Representation.invariants σ) :
    (rootExchangeMap ρ σ v).val = sumAction ρ v.val := rfl

/-- Root exchange in the commutator-pairing formulation. -/
noncomputable def rootExchange [CharZero k] [Fintype X] [Fintype Y]
    (ρ : Representation k X V) (σ : Representation k Y V)
    (c : X →* Y →* kˣ) (hc : CommutesUpTo ρ σ c)
    (hX : LeftNondegenerate c) (hY : LeftNondegenerate (reversePairing c)) :
    Representation.invariants σ ≃ₗ[k] Representation.invariants ρ := by
  have hnX : (Fintype.card X : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hnY : (Fintype.card Y : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply LinearEquiv.ofBijective (rootExchangeMap ρ σ)
  constructor
  · intro v w h
    apply Subtype.ext
    have hvw := congrArg (fun t : Representation.invariants ρ => sumAction σ t.val) h
    change sumAction σ (sumAction ρ v.val) = sumAction σ (sumAction ρ w.val) at hvw
    rw [rootExchange_sum_comp ρ σ c hc hX v.property,
      rootExchange_sum_comp ρ σ c hc hX w.property] at hvw
    exact (smul_right_injective _ hnY) hvw
  · intro w
    refine ⟨(Fintype.card X : k)⁻¹ • rootExchangeMap σ ρ w, ?_⟩
    apply Subtype.ext
    change sumAction ρ ((Fintype.card X : k)⁻¹ • sumAction σ w.val) = w.val
    rw [map_smul, rootExchange_sum_comp σ ρ (reversePairing c) hc.reverse hY w.property]
    simp [smul_smul, hnX]

/-- The dimension equality in Lemma 2.3, under the pairing hypotheses above. -/
theorem rootExchange_finrank [CharZero k] [Finite X] [Finite Y]
    (ρ : Representation k X V) (σ : Representation k Y V)
    (c : X →* Y →* kˣ) (hc : CommutesUpTo ρ σ c)
    (hX : LeftNondegenerate c) (hY : LeftNondegenerate (reversePairing c)) :
    Module.finrank k (Representation.invariants σ) =
      Module.finrank k (Representation.invariants ρ) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  exact (rootExchange ρ σ c hc hX hY).finrank_eq

end FiniteGeneralLinear
