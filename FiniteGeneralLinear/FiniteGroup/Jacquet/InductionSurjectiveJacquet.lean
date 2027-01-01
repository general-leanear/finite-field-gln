module

public import FiniteGeneralLinear.FiniteGroup.Jacquet.SurjectiveJacquet
public import FiniteGeneralLinear.FiniteGroup.Induction.Induction

/-!
# Jacquet restriction of induced representations

For a surjective homomorphism `ψ : P →* L` and a subgroup `S` of `P`,
Jacquet restriction of a representation induced from `S` is induction from
`ψ(S)` of the Jacquet restriction through `S → ψ(S)`. The proof descends the
induced functions through `ψ` and pulls them back in the other direction.
It requires neither a group-theoretic section nor an assumption on the
characteristic or the orders of the groups.
-/

@[expose] public section

noncomputable section
namespace FiniteGeneralLinear

variable {k P L V : Type*} [Field k] [Group P] [Group L]
  [AddCommGroup V] [Module k V]

/-- The canonical surjection from a subgroup to its image under a homomorphism. -/
def subgroupImageMap (ψ : P →* L) (S : Subgroup P) : S →* S.map ψ :=
  (ψ.comp S.subtype).codRestrict (S.map ψ) (fun s => ⟨s.val, s.property, rfl⟩)

/-- Every element of the image subgroup has a preimage in the original subgroup. -/
theorem subgroupImageMap_surjective (ψ : P →* L) (S : Subgroup P) :
    Function.Surjective (subgroupImageMap ψ S) := by
  rintro ⟨l, x, hx, hl⟩
  refine ⟨⟨x, hx⟩, ?_⟩
  exact Subtype.ext hl

/-- A kernel-fixed induced function takes equal values on points with equal images. -/
theorem induced_fixed_eval_eq_of_map_eq (ψ : P →* L) (S : Subgroup P)
    (τ : Representation k S V)
    (f : Representation.invariants ((induced S τ).comp ψ.ker.subtype))
    (p q : P) (h : ψ p = ψ q) : f.val.val p = f.val.val q := by
  let n : ψ.ker := ⟨p⁻¹ * q, by
    change ψ (p⁻¹ * q) = 1
    simp [h]⟩
  have hn := congrArg (fun t : InducedSpace S τ => t.val p) (f.property n)
  change f.val.val (p * n.val) = f.val.val p at hn
  simpa [n] using hn.symm

/-- Values of a kernel-fixed induced function are fixed by the restricted kernel. -/
theorem induced_fixed_eval_mem_imageJacquet (ψ : P →* L) (S : Subgroup P)
    (τ : Representation k S V)
    (f : Representation.invariants ((induced S τ).comp ψ.ker.subtype)) (p : P) :
    f.val.val p ∈ Representation.invariants (τ.comp (subgroupImageMap ψ S).ker.subtype) := by
  intro u
  change τ u.val (f.val.val p) = f.val.val p
  have hu : ψ u.val.val = 1 := by
    have he := congrArg Subtype.val u.property
    exact he
  have hp : ψ (u.val.val * p) = ψ p := by simp [hu]
  calc
    τ u.val (f.val.val p) = f.val.val (u.val.val * p) := (f.val.property u.val p).symm
    _ = f.val.val p := induced_fixed_eval_eq_of_map_eq ψ S τ f _ _ hp

/-- Descend a kernel-fixed induced function to the quotient group. -/
def inducedJacquetDescend (ψ : P →* L) (hψ : Function.Surjective ψ)
    (S : Subgroup P) (τ : Representation k S V) :
    Representation.invariants ((induced S τ).comp ψ.ker.subtype) →ₗ[k]
      InducedSpace (S.map ψ) (surjectiveJacquet (subgroupImageMap ψ S)
        (subgroupImageMap_surjective ψ S) τ) where
  toFun f := ⟨fun l => ⟨f.val.val (Function.surjInv hψ l),
      induced_fixed_eval_mem_imageJacquet ψ S τ f _⟩, by
    intro t l
    obtain ⟨a, rfl⟩ := subgroupImageMap_surjective ψ S t
    apply Subtype.ext
    change f.val.val (Function.surjInv hψ ((ψ a.val) * l)) =
      (surjectiveJacquet (subgroupImageMap ψ S) (subgroupImageMap_surjective ψ S) τ
        (subgroupImageMap ψ S a) ⟨f.val.val (Function.surjInv hψ l), _⟩ : V)
    rw [surjectiveJacquet_action]
    calc
      f.val.val (Function.surjInv hψ (ψ a.val * l)) =
          f.val.val (a.val * Function.surjInv hψ l) := by
            apply induced_fixed_eval_eq_of_map_eq ψ S τ f
            simp only [Function.surjInv_eq hψ, map_mul]
      _ = τ a (f.val.val (Function.surjInv hψ l)) := f.val.property a _⟩
  map_add' := by
    intro f g
    apply Subtype.ext
    funext l
    apply Subtype.ext
    rfl
  map_smul' := by
    intro c f
    apply Subtype.ext
    funext l
    apply Subtype.ext
    rfl

/-- Pull an induced function on the quotient back to the original group. -/
def inducedJacquetAscend (ψ : P →* L) (S : Subgroup P)
    (τ : Representation k S V) :
    InducedSpace (S.map ψ) (surjectiveJacquet (subgroupImageMap ψ S)
        (subgroupImageMap_surjective ψ S) τ) →ₗ[k]
      Representation.invariants ((induced S τ).comp ψ.ker.subtype) where
  toFun f := ⟨⟨fun p => (f.val (ψ p)).val, by
    intro a p
    have h := congrArg Subtype.val (f.property (subgroupImageMap ψ S a) (ψ p))
    change (f.val (ψ (a.val * p))).val = τ a (f.val (ψ p)).val
    rw [map_mul]
    rw [surjectiveJacquet_action] at h
    exact h⟩, by
    intro n
    apply Subtype.ext
    funext p
    change (f.val (ψ (p * n.val))).val = (f.val (ψ p)).val
    have hn : ψ n.val = 1 := n.property
    simp only [map_mul, hn, mul_one]⟩
  map_add' := by
    intro f g
    apply Subtype.ext
    apply Subtype.ext
    funext p
    rfl
  map_smul' := by
    intro c f
    apply Subtype.ext
    apply Subtype.ext
    funext p
    rfl

/-- Pulling back a descended function recovers the original function. -/
theorem inducedJacquetAscend_descend (ψ : P →* L) (hψ : Function.Surjective ψ)
    (S : Subgroup P) (τ : Representation k S V)
    (f : Representation.invariants ((induced S τ).comp ψ.ker.subtype)) :
    inducedJacquetAscend ψ S τ (inducedJacquetDescend ψ hψ S τ f) = f := by
  apply Subtype.ext
  apply Subtype.ext
  funext p
  change f.val.val (Function.surjInv hψ (ψ p)) = f.val.val p
  apply induced_fixed_eval_eq_of_map_eq ψ S τ f
  exact Function.surjInv_eq hψ (ψ p)

/-- Descending a pulled-back function recovers the quotient function. -/
theorem inducedJacquetDescend_ascend (ψ : P →* L) (hψ : Function.Surjective ψ)
    (S : Subgroup P) (τ : Representation k S V)
    (f : InducedSpace (S.map ψ) (surjectiveJacquet (subgroupImageMap ψ S)
      (subgroupImageMap_surjective ψ S) τ)) :
    inducedJacquetDescend ψ hψ S τ (inducedJacquetAscend ψ S τ f) = f := by
  apply Subtype.ext
  funext l
  apply Subtype.ext
  change (f.val (ψ (Function.surjInv hψ l))).val = (f.val l).val
  rw [Function.surjInv_eq hψ]

/-- Jacquet restriction commutes with induction through a surjective quotient. -/
def inducedSurjectiveJacquetEquiv (ψ : P →* L) (hψ : Function.Surjective ψ)
    (S : Subgroup P) (τ : Representation k S V) :
    (surjectiveJacquet ψ hψ (induced S τ)).Equiv
      (induced (S.map ψ) (surjectiveJacquet (subgroupImageMap ψ S)
        (subgroupImageMap_surjective ψ S) τ)) := by
  let e : Representation.invariants ((induced S τ).comp ψ.ker.subtype) ≃ₗ[k]
      InducedSpace (S.map ψ) (surjectiveJacquet (subgroupImageMap ψ S)
        (subgroupImageMap_surjective ψ S) τ) := {
    toFun := inducedJacquetDescend ψ hψ S τ
    invFun := inducedJacquetAscend ψ S τ
    left_inv := inducedJacquetAscend_descend ψ hψ S τ
    right_inv := inducedJacquetDescend_ascend ψ hψ S τ
    map_add' := (inducedJacquetDescend ψ hψ S τ).map_add
    map_smul' := (inducedJacquetDescend ψ hψ S τ).map_smul }
  refine Representation.Equiv.mk e ?_
  intro l
  obtain ⟨p, rfl⟩ := hψ l
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext l
  apply Subtype.ext
  change ((surjectiveJacquet ψ hψ (induced S τ) (ψ p) f : InducedSpace S τ).val
      (Function.surjInv hψ l)) =
    f.val.val (Function.surjInv hψ (l * ψ p))
  rw [surjectiveJacquet_action]
  change f.val.val (Function.surjInv hψ l * p) =
    f.val.val (Function.surjInv hψ (l * ψ p))
  apply induced_fixed_eval_eq_of_map_eq ψ S τ f
  simp only [map_mul, Function.surjInv_eq hψ]

end FiniteGeneralLinear
