module

public import FiniteGeneralLinear.FiniteGroup.Induction.InductionProperties

/-! # Restricting induction to a complement of a normal subgroup -/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k P G V : Type*} [CommRing k] [Group P] [Group G]
  [AddCommGroup V] [Module k V]

/-- Lift a subgroup through a split group homomorphism using its chosen section. -/
def subgroupSection (q : P →* G) (s : G →* P) (hqs : ∀ g, q (s g) = g)
    (H : Subgroup G) : H →* H.comap q :=
  (s.comp H.subtype).codRestrict _ (fun h => by
    change q (s h.val) ∈ H
    rw [hqs]
    exact h.property)

/-- The factor `p * (s (q p))⁻¹` in the inverse-image subgroup after splitting off the section. -/
def sectionRemainder (q : P →* G) (s : G →* P) (hqs : ∀ g, q (s g) = g)
    (H : Subgroup G) (p : P) : H.comap q :=
  ⟨p * (s (q p))⁻¹, by
    change q (p * (s (q p))⁻¹) ∈ H
    simpa only [map_mul, map_inv, hqs, mul_inv_cancel] using H.one_mem⟩

/-- If `q` is split by `s`, induction from `q⁻¹(H)` restricts along `s` to induction from `H`.
The inducing representation may act nontrivially on `ker q`. -/
def inductionRestrictSection (q : P →* G) (s : G →* P) (hqs : ∀ g, q (s g) = g)
    (H : Subgroup G) (ρ : Representation k (H.comap q) V) :
    Representation.Equiv ((induced (H.comap q) ρ).comp s)
      (induced H (ρ.comp (subgroupSection q s hqs H))) := by
  let r := sectionRemainder q s hqs H
  have hr (h : H.comap q) (p : P) :
      r (h.val * p) * subgroupSection q s hqs H ⟨q h.val, h.property⟩ = h * r p := by
    apply Subtype.ext
    change (h.val * p * (s (q (h.val * p)))⁻¹) * s (q h.val) =
      h.val * (p * (s (q p))⁻¹)
    rw [q.map_mul, s.map_mul, mul_inv_rev]
    group
  let restrict : InducedSpace (H.comap q) ρ →ₗ[k]
      InducedSpace H (ρ.comp (subgroupSection q s hqs H)) :=
    { toFun := fun f => ⟨fun g => f.val (s g), by
        intro h g
        change f.val (s (h.val * g)) = ρ (subgroupSection q s hqs H h) (f.val (s g))
        rw [s.map_mul]
        exact f.property (subgroupSection q s hqs H h) (s g)⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let extend : InducedSpace H (ρ.comp (subgroupSection q s hqs H)) →ₗ[k]
      InducedSpace (H.comap q) ρ :=
    { toFun := fun f => ⟨fun p => ρ (r p) (f.val (q p)), by
        intro h p
        change ρ (r (h.val * p)) (f.val (q (h.val * p))) =
          ρ h (ρ (r p) (f.val (q p)))
        have hf := f.property ⟨q h.val, h.property⟩ (q p)
        change f.val (q h.val * q p) =
          ρ (subgroupSection q s hqs H ⟨q h.val, h.property⟩) (f.val (q p)) at hf
        rw [q.map_mul, hf]
        change ρ (r (h.val * p))
          (ρ (subgroupSection q s hqs H ⟨q h.val, h.property⟩) (f.val (q p))) = _
        rw [← Module.End.mul_apply, ← ρ.map_mul, hr, ρ.map_mul, Module.End.mul_apply]⟩
      map_add' := by intros; apply Subtype.ext; funext p; exact (ρ (r p)).map_add _ _
      map_smul' := by intros; apply Subtype.ext; funext p; exact (ρ (r p)).map_smul _ _ }
  refine Representation.Equiv.mk
    { __ := restrict
      invFun := extend
      left_inv := ?_
      right_inv := ?_ } ?_
  · intro f
    apply Subtype.ext
    funext p
    change ρ (r p) (f.val (s (q p))) = f.val p
    rw [← f.property (r p) (s (q p))]
    change f.val (p * (s (q p))⁻¹ * s (q p)) = f.val p
    simp
  · intro f
    apply Subtype.ext
    funext g
    change ρ (r (s g)) (f.val (q (s g))) = f.val g
    have he : r (s g) = 1 := by
      apply Subtype.ext
      change s g * (s (q (s g)))⁻¹ = 1
      rw [hqs, mul_inv_cancel]
    rw [hqs, he, ρ.map_one]
    rfl
  · intro g
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    change f.val (s x * s g) = f.val (s (x * g))
    rw [s.map_mul]

end FiniteGeneralLinear
