module

public import FiniteGeneralLinear.FiniteGroup.Mackey.CoinductionMackeyFixed
public import FiniteGeneralLinear.FiniteGroup.Jacquet.SurjectiveJacquet

/-!
# Double-coset projections on coinduction and Jacquet modules

Restriction of a coinduced representation to a subgroup splits by double
cosets of the inducing image and the subgroup. The projections onto these
pieces are equivariant, orthogonal, and sum to the identity when there are
finitely many double cosets. They descend to the Jacquet representation for
any surjective subgroup quotient, retaining its action on each piece. No
semisimplicity or invertibility of a group order is used.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G H L V : Type*} [Field k] [Group G] [Group H] [Group L]
  [AddCommGroup V] [Module k V]

/-- Restrict a coinduced function to a single double coset. -/
def coindOrbitProjectionFunction (φ : H →* G) (Q : Subgroup G) (τ : Representation k H V)
    (q : DoubleCoset.Quotient (φ.range : Set G) Q) (f : Representation.coindV φ τ) :
    Representation.coindV φ τ := by
  classical
  refine ⟨fun g => if DoubleCoset.mk φ.range Q g = q then f.val g else 0, ?_⟩
  intro h g
  have he : DoubleCoset.mk φ.range Q (φ h * g) = DoubleCoset.mk φ.range Q g :=
    DoubleCoset.mk_mem_mul (H := φ.range) (K := Q) ⟨φ h, ⟨h, rfl⟩⟩ g
  change (if DoubleCoset.mk φ.range Q (φ h * g) = q then f.val (φ h * g) else 0) =
    τ h (if DoubleCoset.mk φ.range Q g = q then f.val g else 0)
  rw [he]
  by_cases hg : DoubleCoset.mk φ.range Q g = q
  · rw [ite_eq_left hg, ite_eq_left hg]
    exact f.property h g
  · rw [ite_eq_right hg, ite_eq_right hg, map_zero]

open Classical in
/-- The single-orbit restriction has the expected pointwise formula. -/
theorem coindOrbitProjectionFunction_apply (φ : H →* G) (Q : Subgroup G)
    (τ : Representation k H V) (q : DoubleCoset.Quotient (φ.range : Set G) Q)
    (f : Representation.coindV φ τ) (g : G) :
    (coindOrbitProjectionFunction φ Q τ q f).val g =
      if DoubleCoset.mk φ.range Q g = q then f.val g else 0 := rfl

/-- Projection to a double-coset piece, equivariant for the subgroup on the
right. -/
def coindOrbitProjection (φ : H →* G) (Q : Subgroup G) (τ : Representation k H V)
    (q : DoubleCoset.Quotient (φ.range : Set G) Q) :
    letI : AddCommGroup (Representation.coindV φ τ) := Module.addCommMonoidToAddCommGroup k
    Representation.IntertwiningMap ((Representation.coind φ τ).comp Q.subtype)
      ((Representation.coind φ τ).comp Q.subtype) := by
  let : AddCommGroup (Representation.coindV φ τ) := Module.addCommMonoidToAddCommGroup k
  classical
  refine {
    toLinearMap := {
      toFun := coindOrbitProjectionFunction φ Q τ q
      map_add' := ?_
      map_smul' := ?_ }
    isIntertwining' := ?_ }
  · intro f f'
    apply Subtype.ext
    funext g
    change (if DoubleCoset.mk φ.range Q g = q then f.val g + f'.val g else 0) =
      (if DoubleCoset.mk φ.range Q g = q then f.val g else 0) +
        (if DoubleCoset.mk φ.range Q g = q then f'.val g else 0)
    by_cases hg : DoubleCoset.mk φ.range Q g = q
    · rw [ite_eq_left hg, ite_eq_left hg, ite_eq_left hg]
    · rw [ite_eq_right hg, ite_eq_right hg, ite_eq_right hg, add_zero]
  · intro c f
    apply Subtype.ext
    funext g
    change (if DoubleCoset.mk φ.range Q g = q then c • f.val g else 0) =
      c • (if DoubleCoset.mk φ.range Q g = q then f.val g else 0)
    by_cases hg : DoubleCoset.mk φ.range Q g = q
    · rw [ite_eq_left hg, ite_eq_left hg]
    · rw [ite_eq_right hg, ite_eq_right hg, smul_zero]
  · intro p
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext g
    simp only [LinearMap.comp_apply]
    change (coindOrbitProjectionFunction φ Q τ q ((Representation.coind φ τ) p.val f)).val g =
      ((Representation.coind φ τ) p.val (coindOrbitProjectionFunction φ Q τ q f)).val g
    rw [coindOrbitProjectionFunction_apply]
    change (if DoubleCoset.mk φ.range Q g = q then f.val (g * p.val) else 0) =
      (coindOrbitProjectionFunction φ Q τ q f).val (g * p.val)
    rw [coindOrbitProjectionFunction_apply]
    rw [DoubleCoset.mk_mul_mem p g]

open Classical in
/-- Pointwise evaluation of a double-coset projection. -/
@[simp] theorem coindOrbitProjection_apply (φ : H →* G) (Q : Subgroup G)
    (τ : Representation k H V) (q : DoubleCoset.Quotient (φ.range : Set G) Q)
    (f : Representation.coindV φ τ) (g : G) :
    (coindOrbitProjection φ Q τ q f).val g =
      if DoubleCoset.mk φ.range Q g = q then f.val g else 0 := rfl

/-- Projection to one double coset is idempotent. -/
theorem coindOrbitProjection_idempotent (φ : H →* G) (Q : Subgroup G)
    (τ : Representation k H V) (q : DoubleCoset.Quotient (φ.range : Set G) Q)
    (f : Representation.coindV φ τ) :
    coindOrbitProjection φ Q τ q (coindOrbitProjection φ Q τ q f) =
      coindOrbitProjection φ Q τ q f := by
  classical
  apply Subtype.ext
  funext g
  rw [coindOrbitProjection_apply, coindOrbitProjection_apply]
  by_cases hg : DoubleCoset.mk φ.range Q g = q
  · rw [ite_eq_left hg]
  · rw [ite_eq_right hg, ite_eq_right hg]

/-- Projections to distinct double cosets are orthogonal. -/
theorem coindOrbitProjection_orthogonal (φ : H →* G) (Q : Subgroup G)
    (τ : Representation k H V) {q r : DoubleCoset.Quotient (φ.range : Set G) Q}
    (hqr : q ≠ r) (f : Representation.coindV φ τ) :
    coindOrbitProjection φ Q τ q (coindOrbitProjection φ Q τ r f) = 0 := by
  classical
  apply Subtype.ext
  funext g
  change (coindOrbitProjection φ Q τ q (coindOrbitProjection φ Q τ r f)).val g = 0
  rw [coindOrbitProjection_apply]
  by_cases hg : DoubleCoset.mk φ.range Q g = q
  · have hgr : DoubleCoset.mk φ.range Q g ≠ r := by rw [hg]; exact hqr
    rw [ite_eq_left hg, coindOrbitProjection_apply, ite_eq_right hgr]
  · rw [ite_eq_right hg]

/-- With finitely many double cosets, the projections sum to the identity. -/
theorem sum_coindOrbitProjection (φ : H →* G) (Q : Subgroup G)
    (τ : Representation k H V) [Fintype (DoubleCoset.Quotient (φ.range : Set G) Q)]
    (f : Representation.coindV φ τ) :
    (∑ q, coindOrbitProjection φ Q τ q f) = f := by
  classical
  apply Subtype.ext
  funext g
  simp only [Submodule.coe_sum, Finset.sum_apply, coindOrbitProjection_apply]
  rw [Finset.sum_eq_single (DoubleCoset.mk φ.range Q g)]
  · rw [ite_eq_left rfl]
  · intro x hx hne
    rw [ite_eq_right hne.symm]
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

/-- The induced double-coset projection on a Jacquet representation. -/
def coindOrbitJacquetProjection (φ : H →* G) (Q : Subgroup G)
    (ψ : Q →* L) (hψ : Function.Surjective ψ) (τ : Representation k H V)
    (q : DoubleCoset.Quotient (φ.range : Set G) Q) :
    (surjectiveJacquet ψ hψ ((Representation.coind φ τ).comp Q.subtype)).IntertwiningMap
      (surjectiveJacquet ψ hψ ((Representation.coind φ τ).comp Q.subtype)) :=
  surjectiveJacquetMap ψ hψ (coindOrbitProjection φ Q τ q)

/-- Jacquet projection is the restriction of the original orbit projection. -/
@[simp] theorem coindOrbitJacquetProjection_coe (φ : H →* G) (Q : Subgroup G)
    (ψ : Q →* L) (hψ : Function.Surjective ψ) (τ : Representation k H V)
    (q : DoubleCoset.Quotient (φ.range : Set G) Q)
    (f : Representation.invariants
      (((Representation.coind φ τ).comp Q.subtype).comp ψ.ker.subtype)) :
    (coindOrbitJacquetProjection φ Q ψ hψ τ q f).val = coindOrbitProjection φ Q τ q f.val := rfl

/-- The Jacquet projection to a single double coset is idempotent. -/
theorem coindOrbitJacquetProjection_idempotent (φ : H →* G) (Q : Subgroup G)
    (ψ : Q →* L) (hψ : Function.Surjective ψ) (τ : Representation k H V)
    (q : DoubleCoset.Quotient (φ.range : Set G) Q)
    (f : Representation.invariants
      (((Representation.coind φ τ).comp Q.subtype).comp ψ.ker.subtype)) :
    coindOrbitJacquetProjection φ Q ψ hψ τ q (coindOrbitJacquetProjection φ Q ψ hψ τ q f) =
      coindOrbitJacquetProjection φ Q ψ hψ τ q f := by
  apply Subtype.ext
  exact coindOrbitProjection_idempotent φ Q τ q f.val

/-- Jacquet projections to distinct double cosets are orthogonal. -/
theorem coindOrbitJacquetProjection_orthogonal (φ : H →* G) (Q : Subgroup G)
    (ψ : Q →* L) (hψ : Function.Surjective ψ) (τ : Representation k H V)
    {q r : DoubleCoset.Quotient (φ.range : Set G) Q} (hqr : q ≠ r)
    (f : Representation.invariants
      (((Representation.coind φ τ).comp Q.subtype).comp ψ.ker.subtype)) :
    coindOrbitJacquetProjection φ Q ψ hψ τ q (coindOrbitJacquetProjection φ Q ψ hψ τ r f) = 0 := by
  apply Subtype.ext
  exact coindOrbitProjection_orthogonal φ Q τ hqr f.val

/-- The Jacquet projections sum to the identity when the double-coset set
is finite. -/
theorem sum_coindOrbitJacquetProjection (φ : H →* G) (Q : Subgroup G)
    (ψ : Q →* L) (hψ : Function.Surjective ψ) (τ : Representation k H V)
    [Fintype (DoubleCoset.Quotient (φ.range : Set G) Q)]
    (f : Representation.invariants
      (((Representation.coind φ τ).comp Q.subtype).comp ψ.ker.subtype)) :
    (∑ q, coindOrbitJacquetProjection φ Q ψ hψ τ q f) = f := by
  apply Subtype.ext
  simp only [Submodule.coe_sum, coindOrbitJacquetProjection_coe]
  change (∑ q, coindOrbitProjection φ Q τ q f.val) = f.val
  exact sum_coindOrbitProjection φ Q τ f.val

end FiniteGeneralLinear
