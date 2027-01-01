module

public import FiniteGeneralLinear.FiniteGroup.Characters.ClassSumJacquet
public import FiniteGeneralLinear.FiniteGroup.Mackey.Mackey

/-! # Central kernels computed on full inducing sections

First compute the kernel operator on sections supported on the inducing
subgroup. Their translates span the induced representation, so the same
scalar acts on every irreducible constituent. This is the full-section
argument used in §3.2.4 of CarmonZelingher2026.

## References

- CarmonZelingher2026, §3.2.4.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G L V : Type*} [Field k] [CharZero k] [Group G] [Fintype G]
  [Group L] [Fintype L] [AddCommGroup V] [Module k V]
  (H : Subgroup G) (p : H →* L) (s : L →* H) (hs : ∀ l, p (s l) = l)
  [Fintype H] [Fintype p.ker] (σ : Representation k L V)
  (f : G → k) (b : L → k)

include hs in
omit [Fintype ↥H] in
/-- The calculation on a section supported on the inducing subgroup. -/
theorem sum_induced_inductionDelta_of_averages
    (hzero : ∀ g, g ∉ H → ∑ u : p.ker, f (g * u.val.val) = 0)
    (hsection : ∀ l : L, ∑ u : p.ker, f ((s l).val * u.val.val) = b l) (v : V) :
    (∑ g : G, f g • induced H (σ.comp p) g (inductionDelta (σ.comp p) v)) =
      inductionDelta (σ.comp p) (∑ l : L, b l • σ l v) := by
  classical
  have hquot (h : H) : (∑ u : p.ker, f (h.val * u.val.val)) = b (p h) :=
    (sum_kernel_right_eq_section H p s hs f h).trans (hsection (p h))
  have hv (u : p.ker) :
      induced H (σ.comp p) u.val.val (inductionDelta (σ.comp p) v) =
        inductionDelta (σ.comp p) v := by
    rw [← inductionDelta_translate]
    change inductionDelta (σ.comp p) (σ (p u.val) v) = _
    rw [u.property, map_one, Module.End.one_apply]
  rw [sum_representation_eq_quotient_of_averages H p s hs
    (induced H (σ.comp p)) f b hzero hquot _ hv]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_smul, ← inductionDelta_translate]
  change b l • inductionDelta (σ.comp p) (σ (p (s l)) v) = _
  rw [hs]

variable [IsAlgClosed k] [Module.Finite k V] [Representation.IsIrreducible σ]

include hs in
omit [Fintype ↥H] in
/-- Full sections and their translates prove that the central operator
on the entire induced representation is the inducing scalar.
-/
theorem classSum_induced_of_section_averages [Finite ↥H]
    (hf : ∀ g h, f (h * g * h⁻¹) = f g) (hb : ∀ l a, b (a * l * a⁻¹) = b l)
    (hzero : ∀ g, g ∉ H → ∑ u : p.ker, f (g * u.val.val) = 0)
    (hsection : ∀ l : L, ∑ u : p.ker, f ((s l).val * u.val.val) = b l) :
    classSum (induced H (σ.comp p)) f hf = classSumScalar σ b • 1 := by
  classical
  let := Fintype.ofFinite (↥H)
  apply kernelOfIntertwiner_injective (σ.comp p) (σ.comp p)
  apply Subtype.ext
  funext g
  apply LinearMap.ext
  intro v
  change (classSum (induced H (σ.comp p)) f hf (inductionDelta (σ.comp p) v)).val g =
    (classSumScalar σ b • inductionDelta (σ.comp p) v).val g
  have he := sum_induced_inductionDelta_of_averages H p s hs σ f b hzero hsection v
  have hσ : (∑ l : L, b l • σ l v) = classSumScalar σ b • v := by
    have hone : (1 : σ.IntertwiningMap σ) v = v := rfl
    simpa only [classSum_apply, Representation.IntertwiningMap.smul_apply, hone] using
      congrArg (fun A : σ.IntertwiningMap σ => A v) (classSum_eq_scalar σ b hb)
  rw [hσ, map_smul] at he
  rw [classSum_apply]
  exact congrArg (fun W : InducedSpace H (σ.comp p) => W.val g) he

variable {W : Type*} [AddCommGroup W] [Module k W] [Module.Finite k W]
  (ρ : Representation k G W) [Representation.IsIrreducible ρ]

include hs in
omit [Fintype ↥H] in
/-- Restrict the scalar identity on the induced representation to any
irreducible constituent. No Jacquet adjunction is used in this proof.
-/
theorem classSumScalar_of_inducing_sections [Finite ↥H]
    (hρ : IsSubrepresentation ρ (induced H (σ.comp p)))
    (hf : ∀ g h, f (h * g * h⁻¹) = f g) (hb : ∀ l a, b (a * l * a⁻¹) = b l)
    (hzero : ∀ g, g ∉ H → ∑ u : p.ker, f (g * u.val.val) = 0)
    (hsection : ∀ l : L, ∑ u : p.ker, f ((s l).val * u.val.val) = b l) :
    classSumScalar ρ f = classSumScalar σ b := by
  classical
  let := Fintype.ofFinite (↥H)
  let := irreducible_nontrivial ρ
  obtain ⟨A, hA⟩ := hρ
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have hAw : A w ≠ 0 := by simpa only [← map_zero A] using fun h => hw (hA h)
  have hρw : (∑ g : G, f g • ρ g w) = classSumScalar ρ f • w := by
    have hone : (1 : ρ.IntertwiningMap ρ) w = w := rfl
    simpa only [classSum_apply, Representation.IntertwiningMap.smul_apply, hone] using
      congrArg (fun T : ρ.IntertwiningMap ρ => T w) (classSum_eq_scalar ρ f hf)
  have he := congrArg (fun T : (induced H (σ.comp p)).IntertwiningMap _ => T (A w))
    (classSum_induced_of_section_averages H p s hs σ f b hf hb hzero hsection)
  simp only [classSum_apply, Representation.IntertwiningMap.smul_apply] at he
  have ha := congrArg A hρw
  simp only [map_sum, map_smul, A.isIntertwining] at ha
  exact smul_left_injective k hAw (ha.symm.trans he)

end FiniteGeneralLinear
