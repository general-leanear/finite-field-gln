module

public import FiniteGeneralLinear.FiniteGroup.Induction.InductionProperties

/-!
# Induction through a quotient

Pulling an induced representation back along a surjection is induction from the
inverse-image subgroup. The equivalence uses pullback of equivariant functions.

## References

- Related induction in stages and base change: Carmon2023, §3.1,
Propositions 3.2–3.4; Theorem 3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k P L V : Type*} [CommRing k] [Group P] [Group L]
  [AddCommGroup V] [Module k V]

/-- The map from the inverse-image subgroup to the original subgroup. -/
def subgroupPullbackMap (φ : P →* L) (H : Subgroup L) : H.comap φ →* H :=
  (φ.comp (H.comap φ).subtype).codRestrict H (fun p => p.property)

/-- An induced function pulled back along a group homomorphism is constant on its fibers. -/
private theorem induced_eq_of_map_eq (φ : P →* L) (H : Subgroup L)
    (σ : Representation k H V) (f : InducedSpace (H.comap φ) (σ.comp (subgroupPullbackMap φ H)))
    (p q : P) (h : φ p = φ q) : f.val p = f.val q := by
  have hd : φ (p * q⁻¹) = 1 := by simp [h]
  let d : H.comap φ := ⟨p * q⁻¹, by change φ (p * q⁻¹) ∈ H; rw [hd]; exact H.one_mem⟩
  have he : subgroupPullbackMap φ H d = 1 := Subtype.ext hd
  have hf := f.property d q
  change f.val (p * q⁻¹ * q) = σ (subgroupPullbackMap φ H d) (f.val q) at hf
  simpa [he] using hf

/-- Inflation commutes with induction from the inverse-image subgroup. -/
def inductionBaseChange (φ : P →* L) (hφ : Function.Surjective φ)
    (H : Subgroup L) (σ : Representation k H V) :
    Representation.Equiv ((induced H σ).comp φ)
      (induced (H.comap φ) (σ.comp (subgroupPullbackMap φ H))) := by
  let s := Function.surjInv hφ
  have hs (l : L) : φ (s l) = l := Function.surjInv_eq hφ l
  let pull : InducedSpace H σ →ₗ[k]
      InducedSpace (H.comap φ) (σ.comp (subgroupPullbackMap φ H)) :=
    { toFun := fun f => ⟨fun p => f.val (φ p), by
        intro h p
        change f.val (φ (h.val * p)) = σ (subgroupPullbackMap φ H h) (f.val (φ p))
        rw [map_mul]
        exact f.property (subgroupPullbackMap φ H h) (φ p)⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let descend : InducedSpace (H.comap φ) (σ.comp (subgroupPullbackMap φ H)) →ₗ[k]
      InducedSpace H σ :=
    { toFun := fun f => ⟨fun l => f.val (s l), by
        intro h l
        let p : H.comap φ := ⟨s h.val, by change φ (s h.val) ∈ H; rw [hs]; exact h.property⟩
        have hp : subgroupPullbackMap φ H p = h := Subtype.ext (hs h.val)
        calc
          f.val (s (h.val * l)) = f.val (s h.val * s l) :=
            induced_eq_of_map_eq φ H σ f _ _ (by simp only [map_mul, hs])
          _ = σ h (f.val (s l)) := by
            have hf := f.property p (s l)
            change f.val (s h.val * s l) = σ (subgroupPullbackMap φ H p) (f.val (s l)) at hf
            rwa [hp] at hf⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact Representation.Equiv.mk
    { __ := pull
      invFun := descend
      left_inv := by intro f; ext l; change f.val (φ (s l)) = f.val l; rw [hs]
      right_inv := by
        intro f
        ext p
        exact induced_eq_of_map_eq φ H σ f _ _ (hs (φ p)) }
    (by
      intro p
      ext f q
      change f.val (φ q * φ p) = f.val (φ (q * p))
      rw [map_mul])

end FiniteGeneralLinear
