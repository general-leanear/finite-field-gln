module

public import FiniteGeneralLinear.FiniteGroup.Characters.ClassSum
public import FiniteGeneralLinear.FiniteGroup.Induction.CoinductionReciprocity
public import FiniteGeneralLinear.FiniteGroup.Jacquet.SplitJacquet
public import FiniteGeneralLinear.FiniteGroup.Jacquet.SplitKernel

/-! # Central kernels restricted to a split Jacquet module

If summing a kernel along the normal subgroup kills its values outside
the inducing subgroup and gives a quotient kernel inside it, its weighted
operator on fixed vectors is exactly the quotient operator. Frobenius
reciprocity then identifies the two Schur scalars on an inducing constituent.

## References

- Related interaction of class sums with Jacquet spaces: Carmon2023,
Theorem 3.15, and §3.17
  (cuspidality criterion).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G L V : Type*} [Field k] [CharZero k] [Group G] [Fintype G]
  [Group L] [Fintype L] [AddCommGroup V] [Module k V]
  (H : Subgroup G) (p : H →* L) (s : L →* H) (hs : ∀ l, p (s l) = l)
  [Fintype p.ker] (ρ : Representation k G V) (f : G → k) (b : L → k)

omit [Fintype G] [Fintype L] [CharZero k] in
include hs in
/-- A kernel sum over a right coset depends only on its quotient image. -/
theorem sum_kernel_right_eq_section (h : H) :
    (∑ u : p.ker, f (h.val * u.val.val)) =
      ∑ u : p.ker, f ((s (p h)).val * u.val.val) := by
  classical
  let u₀ : p.ker := ⟨(s (p h))⁻¹ * h, by
    change p ((s (p h))⁻¹ * h) = 1
    simp [hs]⟩
  have hh : s (p h) * u₀.val = h := by simp [u₀]
  calc
    _ = ∑ u : p.ker, f ((s (p h)).val * (u₀ * u).val.val) := by
      apply Finset.sum_congr rfl
      intro u _
      congr 1
      change h.val * u.val.val = (s (p h)).val * (u₀.val.val * u.val.val)
      rw [← mul_assoc]
      exact congrArg (· * u.val.val) (congrArg Subtype.val hh).symm
    _ = _ := Equiv.sum_comp (Equiv.mulLeft u₀)
      (fun u : p.ker => f ((s (p h)).val * u.val.val))

include hs in
theorem sum_representation_eq_quotient_of_averages
    (hzero : ∀ g, g ∉ H → ∑ u : p.ker, f (g * u.val.val) = 0)
    (hquot : ∀ h : H, ∑ u : p.ker, f (h.val * u.val.val) = b (p h))
    (v : V) (hv : ∀ u : p.ker, ρ u.val.val v = v) :
    (∑ g : G, f g • ρ g v) = ∑ l : L, b l • ρ (s l).val v := by
  classical
  let a : k := Fintype.card p.ker
  have ha : a ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hshift (u : p.ker) :
      (∑ g : G, f (g * u.val.val) • ρ g v) = ∑ g : G, f g • ρ g v := by
    rw [← Equiv.sum_comp (Equiv.mulRight u.val.val⁻¹)
      (fun g => f (g * u.val.val) • ρ g v)]
    apply Finset.sum_congr rfl
    intro g _
    change f ((g * u.val.val⁻¹) * u.val.val) • ρ (g * u.val.val⁻¹) v = _
    rw [inv_mul_cancel_right, map_mul, Module.End.mul_apply]
    exact congrArg (fun w => f g • ρ g w) (hv u⁻¹)
  have hmean :
      (∑ g : G, (∑ u : p.ker, f (g * u.val.val)) • ρ g v) =
        a • ∑ g : G, f g • ρ g v := by
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [hshift, Finset.sum_const, Finset.card_univ]
    exact (Nat.cast_smul_eq_nsmul k _ _).symm
  have hrestrict :
      (∑ g : G, (∑ u : p.ker, f (g * u.val.val)) • ρ g v) =
        ∑ h : H, b (p h) • ρ h.val v := by
    have he := Fintype.sum_subtype_add_sum_subtype (fun g : G => g ∈ H)
      (fun g => (∑ u : p.ker, f (g * u.val.val)) • ρ g v)
    have hz : (∑ g : {g : G // g ∉ H},
        (∑ u : p.ker, f (g.val * u.val.val)) • ρ g.val v) = 0 := by
      apply Finset.sum_eq_zero
      intro g _
      rw [hzero g.val g.property, zero_smul]
    rw [hz, add_zero] at he
    exact he.symm.trans (Finset.sum_congr rfl (fun h _ => by rw [hquot h]))
  have hsplit : (∑ h : H, b (p h) • ρ h.val v) =
      a • ∑ l : L, b l • ρ (s l).val v := by
    rw [← Equiv.sum_comp (splitKernelEquiv p s hs), Fintype.sum_prod_type]
    have ht (l : L) (u : p.ker) :
        b (p (s l * u.val)) • ρ (s l * u.val).val v = b l • ρ (s l).val v := by
      have hu : p u.val = 1 := u.property
      rw [map_mul, hs, hu, mul_one]
      change b l • ρ ((s l).val * u.val.val) v = _
      rw [map_mul, Module.End.mul_apply, hv u]
    simp only [splitKernelEquiv, Equiv.coe_fn_mk, ht, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul k]
    exact (Finset.smul_sum).symm
  exact (smul_right_injective V ha) (hmean.symm.trans (hrestrict.trans hsplit))

variable [IsAlgClosed k] [Module.Finite k V] {W : Type*}
  [AddCommGroup W] [Module k W] [Module.Finite k W]
  (σ : Representation k L W)

include s hs in
theorem classSumScalar_of_split_averages [Representation.IsIrreducible ρ]
    [Representation.IsIrreducible σ]
    (hρ : IsSubrepresentation ρ (induced H (σ.comp p)))
    (hf : ∀ g h, f (h * g * h⁻¹) = f g) (hb : ∀ l a, b (a * l * a⁻¹) = b l)
    (hzero : ∀ g, g ∉ H → ∑ u : p.ker, f (g * u.val.val) = 0)
    (hquot : ∀ h : H, ∑ u : p.ker, f (h.val * u.val.val) = b (p h)) :
    classSumScalar ρ f = classSumScalar σ b := by
  let := irreducible_nontrivial ρ
  have hd := hρ.finrank_ne_zero
  rw [(coindHomEquiv H.subtype ρ (σ.comp p)).finrank_eq,
    (splitJacquetAdjunction p s hs (ρ.comp H.subtype) σ).finrank_eq] at hd
  obtain ⟨A, hA⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k)).mp (Nat.pos_of_ne_zero hd)
  obtain ⟨v, hv⟩ : ∃ v, A v ≠ 0 := by
    by_contra! he
    exact hA (Representation.IntertwiningMap.ext (LinearMap.ext he))
  have he : classSumScalar ρ f • v =
      ∑ l : L, b l • splitJacquet p s (ρ.comp H.subtype) l v := by
    apply Subtype.ext
    have ht := sum_representation_eq_quotient_of_averages H p s hs ρ f b hzero hquot
      v.val v.property
    have hc := congrArg (fun T : ρ.IntertwiningMap ρ => T v.val) (classSum_eq_scalar ρ f hf)
    have hone (w : V) : (1 : ρ.IntertwiningMap ρ) w = w := rfl
    simp only [classSum_apply, Representation.IntertwiningMap.smul_apply, hone] at hc
    simpa [splitJacquet] using hc.symm.trans ht
  have hbv : (∑ l : L, b l • σ l (A v)) = classSumScalar σ b • A v := by
    have h := congrArg (fun T : σ.IntertwiningMap σ => T (A v)) (classSum_eq_scalar σ b hb)
    have hone (w : W) : (1 : σ.IntertwiningMap σ) w = w := rfl
    simpa only [classSum_apply, Representation.IntertwiningMap.smul_apply, hone] using h
  have ha := congrArg A he
  simp only [map_smul, map_sum, A.isIntertwining] at ha
  rw [hbv] at ha
  exact smul_left_injective k hv ha

include hs in
/-- The quotient identity need only be checked on the chosen section. -/
theorem classSumScalar_of_split_section_averages [Representation.IsIrreducible ρ]
    [Representation.IsIrreducible σ]
    (hρ : IsSubrepresentation ρ (induced H (σ.comp p)))
    (hf : ∀ g h, f (h * g * h⁻¹) = f g) (hb : ∀ l a, b (a * l * a⁻¹) = b l)
    (hzero : ∀ g, g ∉ H → ∑ u : p.ker, f (g * u.val.val) = 0)
    (hsection : ∀ l : L, ∑ u : p.ker, f ((s l).val * u.val.val) = b l) :
    classSumScalar ρ f = classSumScalar σ b := by
  apply classSumScalar_of_split_averages H p s hs ρ f b σ hρ hf hb hzero
  intro h
  exact (sum_kernel_right_eq_section H p s hs f h).trans (hsection (p h))

end FiniteGeneralLinear
