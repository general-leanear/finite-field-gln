module

public import FiniteGeneralLinear.Whittaker.Derivatives.CuspidalDerivatives
public import FiniteGeneralLinear.ParabolicInduction.Blocks.FirstBlock
public import FiniteGeneralLinear.ParabolicInduction.Support.JacquetSupport

/-!
# Embedding derivative constituents in Jacquet modules

The embedding records equivariance for the initial block and lifting of
rectangle-fixed vectors. These two properties persist under `Φ⁻`; applying
`Ψ⁻` then gives an actual injection into the appropriate Jacquet module.

## References

- Carmon2023, §6.1.2; Math738Lectures, Theorem 6.8; Moshe2008,
Chapter 6.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F : Type*} [Field F] {n m : ℕ}

theorem affineMatrix_zero_entry (A : Matrix (Fin m) (Fin m) F) (i j : Fin (m + 1)) :
    affineMatrix A 0 i j =
      if hij : i.val < m ∧ j.val < m then A ⟨i.val, hij.1⟩ ⟨j.val, hij.2⟩
      else (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i j := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp
    · simp [i.isLt, j.isLt]

/-- Appending one identity coordinate is compatible with an initial-block embedding. -/
theorem firstBlockEmbedding_step (h : m + 1 ≤ n) (g : GeneralLinear m F) :
    firstBlockEmbedding h (affineElement g 0) =
      firstBlockEmbedding (Nat.le_trans (Nat.le_succ m) h) g := by
  apply Units.ext
  ext i j
  rw [firstBlockEmbedding_entry, firstBlockEmbedding_entry]
  by_cases hij : i.val < m + 1 ∧ j.val < m + 1
  · rw [dite_eq_left hij]
    change affineMatrix g.val 0 ⟨i.val, hij.1⟩ ⟨j.val, hij.2⟩ = _
    rw [affineMatrix_zero_entry]
    by_cases hij' : i.val < m ∧ j.val < m <;>
      simp [hij', Matrix.one_apply, Fin.ext_iff]
  · have hij' : ¬ (i.val < m ∧ j.val < m) := by omega
    rw [dite_eq_right hij, dite_eq_right hij']

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- An embedding of a stage of the mirabolic derivative tower in the original space. -/
structure DerivativeEmbedding (π : Representation ℂ (GeneralLinear n F) V)
    (ρ : Representation ℂ (mirabolic (F := F) m) W) (h : m + 1 ≤ n) where
  /-- The linear map realizing the derivative embedding in the target representation. -/
  toLinearMap : W →ₗ[ℂ] V
  injective : Function.Injective toLinearMap
  equivariant (g : mirabolic (F := F) m) (w : W) :
    toLinearMap (ρ g w) = π (firstBlockEmbedding h g.val) (toLinearMap w)
  lift_fixed (a : ℕ) (ha₀ : 0 < a) (ha : a ≤ m) (w : W)
    (hw : ∀ g : mirabolic (F := F) m, RectangleShape a g.val.val → ρ g w = w)
    (g : GeneralLinear n F) (hg : RectangleShape a g.val) :
    π g (toLinearMap w) = toLinearMap w

/-- The derivative tower begins with the ordinary mirabolic restriction. -/
def DerivativeEmbedding.restriction
    (π : Representation ℂ (GeneralLinear (n + 1) F) V) :
    DerivativeEmbedding π (π.comp (mirabolic n).subtype) le_rfl where
  toLinearMap := LinearMap.id
  injective := Function.injective_id
  equivariant g w := by simp
  lift_fixed a ha₀ ha w hw g hg := by
    have hm : g ∈ mirabolic n := by
      funext j
      exact hg (Fin.last n) j (by simp only [Fin.val_last]; omega)
    exact hw ⟨g, hm⟩ hg

/-- A rectangle-fixed vector in a character derivative is fixed by the larger rectangle. -/
theorem phiMinus_fixed_rectangle (ψ : AddChar F ℂ)
    (ρ : Representation ℂ (mirabolic (F := F) (m + 1)) W)
    {a : ℕ} (ha : a ≤ m) (v : PhiMinusSpace ψ ρ)
    (hv : ∀ g : mirabolic (F := F) m,
      RectangleShape a g.val.val → phiMinus ψ ρ g v = v)
    (g : mirabolic (F := F) (m + 1)) (hg : RectangleShape a g.val.val) :
    ρ g v.val = v.val := by
  let g₀ : mirabolic (F := F) m := ⟨mirabolicQuotient g, hg.corner_mem_mirabolic ha⟩
  have hs : ρ (mirabolicSection (mirabolicQuotient g)) v.val = v.val :=
    (phiMinus_apply ψ ρ g₀ v).symm.trans (congrArg Subtype.val (hv g₀ hg.corner))
  have hr := (mem_phiMinusSpace_iff ψ ρ v.val).mp v.property
    (Multiplicative.ofAdd (fun i => g.val.val i.castSucc (Fin.last (m + 1))))
  change ρ _ v.val = ψ (g.val.val (Fin.last m).castSucc (Fin.last (m + 1))) • v.val at hr
  rw [hg.last_column_zero ha] at hr
  simp only [AddChar.map_zero_eq_one, one_smul] at hr
  calc
    ρ g v.val = ρ (radicalEmbedding
        (Multiplicative.ofAdd (fun i => g.val.val i.castSucc (Fin.last (m + 1)))))
        (ρ (mirabolicSection (mirabolicQuotient g)) v.val) := by
      rw [← Module.End.mul_apply, ← ρ.map_mul, mirabolic_factor]
    _ = v.val := by rw [hs, hr]

/-- The embedding data persist at the next character-derivative stage. -/
def DerivativeEmbedding.phiMinus
    {π : Representation ℂ (GeneralLinear n F) V}
    {ρ : Representation ℂ (mirabolic (F := F) (m + 1)) W} {h : m + 1 + 1 ≤ n}
    (E : DerivativeEmbedding π ρ h) (ψ : AddChar F ℂ) :
    DerivativeEmbedding π (Whittaker.phiMinus ψ ρ)
      (Nat.le_trans (Nat.le_succ (m + 1)) h) where
  toLinearMap := E.toLinearMap.comp (PhiMinusSpace ψ ρ).subtype
  injective := E.injective.comp Subtype.val_injective
  equivariant g v := by
    change E.toLinearMap (Whittaker.phiMinus ψ ρ g v).val = _
    rw [phiMinus_apply, E.equivariant]
    exact congrArg (fun x => π x (E.toLinearMap v.val)) (firstBlockEmbedding_step h g.val)
  lift_fixed a ha₀ ha v hv g hg :=
    E.lift_fixed a ha₀ (by omega) v.val (phiMinus_fixed_rectangle ψ ρ ha v hv) g hg

/-- The untwisted derivative embeds into the first-factor restriction of a Jacquet module. -/
def DerivativeEmbedding.psiMinusToJacquet
    {π : Representation ℂ (GeneralLinear n F) V}
    {ρ : Representation ℂ (mirabolic (F := F) m) W} {h : m + 1 ≤ n}
    (E : DerivativeEmbedding π ρ h) (hm : 0 < m) :
    Representation.IntertwiningMap (psiMinus ρ)
      (twoFirstJacquet (initialCoordinates (Nat.le_trans (Nat.le_succ m) h)) π) where
  toLinearMap :=
    { toFun := fun v => ⟨E.toLinearMap v.val, by
        intro u
        apply E.lift_fixed m hm le_rfl v.val
        · intro g hg
          exact v.property ⟨g, hg.quotient_eq_one⟩
        · exact two_kernel_rectangle _ (fun _ => rfl) (fun _ => rfl) u⟩
      map_add' := by intros; apply Subtype.ext; exact E.toLinearMap.map_add _ _
      map_smul' := by intros; apply Subtype.ext; exact E.toLinearMap.map_smul _ _ }
  isIntertwining' g := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change E.toLinearMap (ρ (mirabolicSection g) v.val) =
      π (firstBlockEmbedding (Nat.le_trans (Nat.le_succ m) h) g) (E.toLinearMap v.val)
    rw [E.equivariant]
    exact congrArg (fun x => π x (E.toLinearMap v.val)) (firstBlockEmbedding_step h g)

theorem DerivativeEmbedding.psiMinusToJacquet_injective
    {π : Representation ℂ (GeneralLinear n F) V}
    {ρ : Representation ℂ (mirabolic (F := F) m) W} {h : m + 1 ≤ n}
    (E : DerivativeEmbedding π ρ h) (hm : 0 < m) :
    Function.Injective (E.psiMinusToJacquet hm) := by
  intro v w he
  exact Subtype.ext (E.injective (congrArg Subtype.val he))

end FiniteGeneralLinear.Whittaker
