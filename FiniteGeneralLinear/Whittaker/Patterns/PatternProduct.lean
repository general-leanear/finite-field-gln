module

public import FiniteGeneralLinear.Whittaker.Patterns.PatternCoordinates
public import Mathlib.Data.Fintype.EquivFin

/-! # Product coordinates for disjoint complementary unipotent patterns

Disjoint closed subpatterns have trivial intersection. Independent root
coordinates give the cardinality of their union, so multiplication is a
bijection onto the full pattern. This proves the actual change of finite
summation used in the recursive Speh functional.

## References

- Related product law for root-pattern subgroups: Carmon2023, §4.1,
root subgroups and pattern
  subgroups.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.RootPattern

variable {F : Type*} [Field F] [Finite F] {n r : ℕ}
  (P H Y : RootPattern n)

theorem eq_one_of_mem_disjoint_patterns
    (hdis : ∀ x y, ¬ (H.rel x y ∧ Y.rel x y))
    (g : GeneralLinear n F) (hH : g ∈ H.subgroup) (hY : g ∈ Y.subgroup) : g = 1 := by
  apply Units.ext
  ext x y
  by_cases hh : H.rel x y
  · exact (Y.mem_subgroup g).mp hY x y (fun hy => hdis x y ⟨hh, hy⟩)
  · exact (H.mem_subgroup g).mp hH x y hh

/-- Decompose the positions of a pattern into the disjoint union of the positions of two
subpatterns. -/
def positionsSumEquiv
    (hpart : ∀ x y, P.rel x y ↔ H.rel x y ∨ Y.rel x y)
    (hdis : ∀ x y, ¬ (H.rel x y ∧ Y.rel x y)) :
    H.Positions ⊕ Y.Positions ≃ P.Positions := by
  let f : H.Positions ⊕ Y.Positions → P.Positions :=
    Sum.elim (fun p => ⟨p.val, (hpart _ _).mpr (Or.inl p.property)⟩)
      (fun p => ⟨p.val, (hpart _ _).mpr (Or.inr p.property)⟩)
  apply Equiv.ofBijective f
  constructor
  · intro p q hpq
    cases p with
    | inl p =>
      cases q with
      | inl q =>
        have he : p.val = q.val := congrArg (fun z : P.Positions => z.val) hpq
        exact congrArg Sum.inl (Subtype.ext he)
      | inr q =>
        have he : p.val = q.val := congrArg Subtype.val hpq
        exact (hdis _ _ ⟨p.property, he.symm ▸ q.property⟩).elim
    | inr p =>
      cases q with
      | inl q =>
        have he : p.val = q.val := congrArg Subtype.val hpq
        exact (hdis _ _ ⟨he.symm ▸ q.property, p.property⟩).elim
      | inr q =>
        have he : p.val = q.val := congrArg (fun z : P.Positions => z.val) hpq
        exact congrArg Sum.inr (Subtype.ext he)
  · intro p
    rcases (hpart _ _).mp p.property with hp | hp
    · exact ⟨Sum.inl ⟨p.val, hp⟩, rfl⟩
    · exact ⟨Sum.inr ⟨p.val, hp⟩, rfl⟩

/-- Multiplication gives the full finite-field pattern, without a normality assumption. -/
def productEquiv (grade : Fin n → Fin r)
    (hgrade : ∀ x y, P.rel x y → grade x < grade y)
    (hpart : ∀ x y, P.rel x y ↔ H.rel x y ∨ Y.rel x y)
    (hdis : ∀ x y, ¬ (H.rel x y ∧ Y.rel x y)) :
    H.subgroup (F := F) × Y.subgroup (F := F) ≃ P.subgroup (F := F) := by
  classical
  have hHP : H.subgroup (F := F) ≤ P.subgroup :=
    H.subgroup_le (fun x y h => (hpart x y).mpr (Or.inl h))
  have hYP : Y.subgroup (F := F) ≤ P.subgroup :=
    Y.subgroup_le (fun x y h => (hpart x y).mpr (Or.inr h))
  let f : H.subgroup (F := F) × Y.subgroup (F := F) → P.subgroup (F := F) :=
    fun z => ⟨z.1.val * z.2.val, P.subgroup.mul_mem (hHP z.1.property) (hYP z.2.property)⟩
  have hi : Function.Injective f := by
    rintro ⟨h, y⟩ ⟨h', y'⟩ he
    have hmul : h.val * y.val = h'.val * y'.val := congrArg Subtype.val he
    have heq : h'.val⁻¹ * h.val = y'.val * y.val⁻¹ := by
      calc
        h'.val⁻¹ * h.val = h'.val⁻¹ * (h.val * y.val) * y.val⁻¹ := by group
        _ = y'.val * y.val⁻¹ := by rw [hmul]; group
    have hone : h'.val⁻¹ * h.val = 1 :=
      H.eq_one_of_mem_disjoint_patterns Y hdis _
        (H.subgroup.mul_mem (H.subgroup.inv_mem h'.property) h.property)
        (heq ▸ Y.subgroup.mul_mem y'.property (Y.subgroup.inv_mem y.property))
    have hh : h = h' := Subtype.ext (inv_mul_eq_one.mp hone).symm
    subst h'
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel hmul))
  have hpositions : Nat.card P.Positions = Nat.card H.Positions + Nat.card Y.Positions := by
    simpa only [Nat.card_sum] using
      (Nat.card_congr (P.positionsSumEquiv H Y hpart hdis)).symm
  have hc : Nat.card (H.subgroup (F := F) × Y.subgroup (F := F)) =
      Nat.card (P.subgroup (F := F)) := by
    rw [Nat.card_prod, P.card_subgroup grade hgrade,
      H.card_subgroup grade (fun x y h => hgrade x y ((hpart x y).mpr (Or.inl h))),
      Y.card_subgroup grade (fun x y h => hgrade x y ((hpart x y).mpr (Or.inr h))),
      hpositions, pow_add]
  let := Fintype.ofFinite (H.subgroup (F := F))
  let := Fintype.ofFinite (Y.subgroup (F := F))
  let := Fintype.ofFinite (P.subgroup (F := F))
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi, by simpa only [Nat.card_eq_fintype_card] using hc⟩)

@[simp] theorem productEquiv_apply (grade : Fin n → Fin r)
    (hgrade : ∀ x y, P.rel x y → grade x < grade y)
    (hpart : ∀ x y, P.rel x y ↔ H.rel x y ∨ Y.rel x y)
    (hdis : ∀ x y, ¬ (H.rel x y ∧ Y.rel x y))
    (h : H.subgroup (F := F)) (y : Y.subgroup (F := F)) :
    (P.productEquiv H Y grade hgrade hpart hdis (h, y)).val = h.val * y.val := rfl

end FiniteGeneralLinear.RootPattern
