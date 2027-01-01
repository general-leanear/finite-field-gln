module

public import FiniteGeneralLinear.Whittaker.Derivatives.DerivativeWhittaker
public import FiniteGeneralLinear.ParabolicInduction.Blocks.TwoBlocks
public import FiniteGeneralLinear.ParabolicInduction.Blocks.BlockNormalization

/-! # Cuspidality along the mirabolic derivative tower

A proper two-block radical consists of matrices that differ from the identity
only in a top-right rectangle. This description lets us pass its fixed-vector
vanishing to a character derivative, without introducing coordinate casts for
each iterated derivative.

## References

- Carmon2023, §6.1.2
(Bernstein–Zelevinsky derivatives); Math738Lectures,
Theorem 6.8 and the
  cuspidal-derivative discussion; Moshe2008, Chapter 6.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F V : Type*} [Field F] {n : ℕ} [AddCommGroup V] [Module ℂ V]

/-- Matrices in the radical of the standard parabolic with cut after coordinate `a`. -/
def RectangleShape (a : ℕ) (A : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ i j, ¬ (i.val < a ∧ a ≤ j.val) → A i j = (1 : Matrix (Fin n) (Fin n) F) i j

/-- Vanishing of fixed vectors under every proper two-block radical in the mirabolic group. -/
def IsMirabolicCuspidal (π : Representation ℂ (mirabolic (F := F) n) V) : Prop :=
  ∀ a : ℕ, 0 < a → a ≤ n → ∀ v : V,
    (∀ g : mirabolic (F := F) n, RectangleShape a g.val.val → π g v = v) → v = 0

/-- The kernel of a two-block Levi quotient has precisely the allowed rectangle of entries. -/
theorem two_kernel_rectangle {a b : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n)
    (he₀ : ∀ i, (e (.inl i)).val = i.val)
    (he₁ : ∀ j, (e (.inr j)).val = a + j.val)
    (u : (BlockDecomposition.two e).projection (F := F) |>.ker) :
    RectangleShape a u.val.val.val := by
  intro i j hij
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  cases i with
  | inl i => cases j with
    | inl j =>
      have he := congrArg (fun d => (d 0).val i j) u.property
      change u.val.val.val (e (.inl i)) (e (.inl j)) =
        (1 : Matrix (Fin a) (Fin a) F) i j at he
      simpa only [Matrix.one_apply, e.injective.eq_iff, Sum.inl.injEq] using he
    | inr j =>
      exact (hij ⟨by rw [he₀]; exact i.isLt, by rw [he₁]; omega⟩).elim
  | inr i => cases j with
    | inl j =>
      have he := u.val.property (show (BlockDecomposition.two e).index (e (.inl j)) <
          (BlockDecomposition.two e).index (e (.inr i)) by simp)
      rw [he]
      exact (Matrix.one_apply_ne (by
        intro hh
        exact Sum.inr_ne_inl (e.injective hh))).symm
    | inr j =>
      have he := congrArg (fun d => (d 1).val i j) u.property
      change u.val.val.val (e (.inr i)) (e (.inr j)) =
        (1 : Matrix (Fin b) (Fin b) F) i j at he
      simpa only [Matrix.one_apply, e.injective.eq_iff, Sum.inr.injEq] using he

/-- Restriction of a cuspidal general-linear representation has no proper-radical fixed vectors. -/
theorem isMirabolicCuspidal_restriction (π : Representation ℂ (GeneralLinear (n + 1) F) V)
    (hπ : IsCuspidal π) : IsMirabolicCuspidal (π.comp (mirabolic n).subtype) := by
  classical
  intro a ha₀ ha v hv
  let b := n + 1 - a
  have hb : 0 < b := by dsimp [b]; omega
  have hsum : a + b = n + 1 := Nat.add_sub_of_le (by omega)
  let e : Fin a ⊕ Fin b ≃ Fin (n + 1) := finSumFinEquiv.trans (finCongr hsum)
  let D := BlockDecomposition.two e
  have hactive : D.active = Finset.univ := by
    ext i
    simp only [BlockDecomposition.mem_active, Finset.mem_univ, iff_true]
    fin_cases i
    · exact ha₀
    · exact hb
  have hz := D.invariants_eq_bot_of_isCuspidal π hπ (by
    rw [hactive, Finset.card_univ]
    change 1 < 2
    decide)
  have hfix : v ∈ Representation.invariants
      ((π.comp D.parabolic.subtype).comp D.projection.ker.subtype) := by
    intro u
    have hu := two_kernel_rectangle e (fun _ => rfl) (fun _ => rfl) u
    have hm : u.val.val ∈ mirabolic n := by
      funext j
      exact hu (Fin.last n) j (by simp only [Fin.val_last]; omega)
    exact hv ⟨u.val.val, hm⟩ hu
  simpa only [hz, Submodule.mem_bot] using hfix

theorem RectangleShape.corner {a : ℕ} {g : mirabolic (F := F) n}
    (hg : RectangleShape a g.val.val) : RectangleShape a (mirabolicQuotient g).val := by
  intro i j hij
  simpa only [mirabolicQuotient_entry, Matrix.one_apply, Fin.castSucc_inj] using
    hg i.castSucc j.castSucc hij

theorem RectangleShape.corner_mem_mirabolic {a : ℕ}
    {g : mirabolic (F := F) (n + 1)} (ha : a ≤ n) (hg : RectangleShape a g.val.val) :
    mirabolicQuotient g ∈ mirabolic n := by
  funext j
  exact hg.corner (Fin.last n) j (by simp only [Fin.val_last]; omega)

theorem RectangleShape.last_column_zero {a : ℕ}
    {g : mirabolic (F := F) (n + 1)} (ha : a ≤ n) (hg : RectangleShape a g.val.val) :
    g.val.val (Fin.last n).castSucc (Fin.last (n + 1)) = 0 := by
  have he := hg (Fin.last n).castSucc (Fin.last (n + 1)) (by
    simp only [Fin.val_castSucc, Fin.val_last]; omega)
  simpa using he

theorem RectangleShape.quotient_eq_one {g : mirabolic (F := F) n}
    (hg : RectangleShape n g.val.val) : mirabolicQuotient g = 1 := by
  apply Units.ext
  ext i j
  exact hg.corner i j (by have := j.isLt; omega)

/-- A nonterminal cuspidal mirabolic representation has zero untwisted derivative. -/
theorem IsMirabolicCuspidal.psiMinus_eq_bot
    {π : Representation ℂ (mirabolic (F := F) (n + 1)) V} (hπ : IsMirabolicCuspidal π) :
    PsiMinusSpace π = ⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  apply hπ (n + 1) (Nat.succ_pos n) le_rfl v
  intro g hg
  exact hv ⟨g, hg.quotient_eq_one⟩

/-- Proper-radical fixed-vector vanishing passes to the character derivative. -/
theorem IsMirabolicCuspidal.phiMinus (ψ : AddChar F ℂ)
    {π : Representation ℂ (mirabolic (F := F) (n + 1)) V} (hπ : IsMirabolicCuspidal π) :
    IsMirabolicCuspidal (phiMinus ψ π) := by
  intro a ha₀ ha v hv
  apply Subtype.ext
  apply hπ a ha₀ (by omega) v.val
  intro g hg
  let g₀ : mirabolic (F := F) n := ⟨mirabolicQuotient g, hg.corner_mem_mirabolic ha⟩
  have hs : π (mirabolicSection (mirabolicQuotient g)) v.val = v.val :=
    (phiMinus_apply ψ π g₀ v).symm.trans (congrArg Subtype.val (hv g₀ hg.corner))
  have hr := (mem_phiMinusSpace_iff ψ π v.val).mp v.property
    (Multiplicative.ofAdd (fun i => g.val.val i.castSucc (Fin.last (n + 1))))
  change π _ v.val = ψ (g.val.val (Fin.last n).castSucc (Fin.last (n + 1))) • v.val at hr
  rw [hg.last_column_zero ha] at hr
  simp only [AddChar.map_zero_eq_one, one_smul] at hr
  calc
    π g v.val = π (radicalEmbedding
        (Multiplicative.ofAdd (fun i => g.val.val i.castSucc (Fin.last (n + 1)))))
        (π (mirabolicSection (mirabolicQuotient g)) v.val) := by
      rw [← Module.End.mul_apply, ← π.map_mul, mirabolic_factor]
    _ = v.val := by rw [hs, hr]

/-- Cuspidality keeps a nonzero character derivative at every nonterminal step. -/
theorem IsMirabolicCuspidal.phiMinus_ne_bot [Finite F] [Nontrivial V]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    {π : Representation ℂ (mirabolic (F := F) (n + 1)) V} (hπ : IsMirabolicCuspidal π) :
    PhiMinusSpace ψ π ≠ ⊥ := by
  intro he
  let : Subsingleton (PhiMinusSpace ψ π) := Submodule.subsingleton_iff_eq_bot.mpr he
  let : Subsingleton (PsiMinusSpace π) :=
    Submodule.subsingleton_iff_eq_bot.mpr hπ.psiMinus_eq_bot
  let e := bernsteinZelevinskySplitting ψ hψ π
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact hv (e.injective (Subsingleton.elim _ _))

end FiniteGeneralLinear.Whittaker
