module

public import FiniteGeneralLinear.FiniteGroup.Induction.InductionCosetAdjunction
public import FiniteGeneralLinear.FiniteGroup.Induction.InductionExactness
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The coset pairing for induction and contragredience

Pair values of an induced section and an induced covector, then sum over
cosets. The resulting equivariant pairing separates sections in every
coefficient characteristic. No group order is inverted.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped BigOperators

variable {k G W : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W]
  (H : Subgroup G) (ρ : Representation k H W)

/-- Evaluation at the identity sends an inducing covector to a covector on
the induced representation and respects the subgroup action. -/
def inducedDualEvaluation :
    ρ.dual.IntertwiningMap ((induced H ρ).dual.comp H.subtype) where
  toLinearMap :=
    { toFun := fun φ =>
        { toFun := fun f => φ (f.val 1)
          map_add' := by intro f g; simp
          map_smul' := by intro c f; simp }
      map_add' := by intro φ ψ; ext f; rfl
      map_smul' := by intro c φ; ext f; rfl }
  isIntertwining' h := by
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro f
    simp only [LinearMap.comp_apply, MonoidHom.comp_apply, Subgroup.subtype_apply,
      Representation.dual_apply, Module.Dual.transpose_apply]
    change φ (ρ h⁻¹ (f.val 1)) = φ (f.val (1 * h.val⁻¹))
    have hf := f.property h⁻¹ 1
    change f.val (h.val⁻¹ * 1) = ρ h⁻¹ (f.val 1) at hf
    simpa only [one_mul, mul_one] using congrArg φ hf.symm

variable [Fintype (RightCosets H)]

/-- The coset pairing, viewed as an intertwiner from the induced dual to
the contragredient of the induced representation. -/
def inducedDualCosetPairing :
    (induced H ρ.dual).IntertwiningMap (induced H ρ).dual :=
  modularInductionLeftLift H ρ.dual (induced H ρ).dual (inducedDualEvaluation H ρ)

/-- A summand in the pairing, indexed by a right coset. -/
def inducedDualCosetPairTerm (f : InducedSpace H ρ) (φ : InducedSpace H ρ.dual)
    (q : RightCosets H) : k :=
  leftAdjunctionCosetTerm H ρ.dual (induced H ρ).dual (inducedDualEvaluation H ρ) φ q f

omit [Fintype (RightCosets H)] in
/-- On a representative, the summand is the usual pairing of values. -/
theorem inducedDualCosetPairTerm_mk (f : InducedSpace H ρ) (φ : InducedSpace H ρ.dual)
    (g : G) : inducedDualCosetPairTerm H ρ f φ (rightCoset H g) = φ.val g (f.val g) := by
  rw [inducedDualCosetPairTerm, leftAdjunctionCosetTerm_mk]
  simp only [Representation.dual_apply, Module.Dual.transpose_apply, inv_inv]
  change φ.val g (f.val (1 * g)) = φ.val g (f.val g)
  rw [one_mul]

/-- The induced pairing is exactly the coset sum used in the manuscript. -/
theorem inducedDualCosetPairing_apply (f : InducedSpace H ρ) (φ : InducedSpace H ρ.dual) :
    inducedDualCosetPairing H ρ φ f = ∑ q : RightCosets H, inducedDualCosetPairTerm H ρ f φ q := by
  change (∑ q : RightCosets H,
    leftAdjunctionCosetTerm H ρ.dual (induced H ρ).dual (inducedDualEvaluation H ρ) φ q) f = _
  rw [LinearMap.sum_apply]
  rfl

/-- Pairing with a dual section supported on `H` recovers evaluation at
the identity. -/
theorem inducedDualCosetPairing_delta (f : InducedSpace H ρ) (φ : Module.Dual k W) :
    inducedDualCosetPairing H ρ (inductionDelta ρ.dual φ) f = φ (f.val 1) := by
  have h := modularInductionLeftEvaluation_lift H ρ.dual (induced H ρ).dual
    (inducedDualEvaluation H ρ)
  have he := congrArg (fun A => A φ f) h
  exact he

/-- The coset pairing separates the original induced sections. -/
theorem inducedDualCosetPairing_separates (f : InducedSpace H ρ)
    (h : ∀ φ : InducedSpace H ρ.dual, inducedDualCosetPairing H ρ φ f = 0) : f = 0 := by
  apply Subtype.ext
  funext g
  apply (Module.forall_dual_apply_eq_zero_iff k (f.val g)).mp
  intro φ
  have hv := h (induced H ρ.dual g⁻¹ (inductionDelta ρ.dual φ))
  rw [(inducedDualCosetPairing H ρ).isIntertwining] at hv
  simp only [Representation.dual_apply, Module.Dual.transpose_apply, inv_inv] at hv
  change inducedDualCosetPairing H ρ (inductionDelta ρ.dual φ) (induced H ρ g f) = 0 at hv
  rw [inducedDualCosetPairing_delta] at hv
  change φ (f.val (1 * g)) = 0 at hv
  simpa only [one_mul] using hv

/-- Pairing an arbitrary induced covector with a section supported on `H`
recovers its value at the identity on the chosen vector. -/
theorem inducedDualCosetPairing_section_delta (φ : InducedSpace H ρ.dual) (v : W) :
    inducedDualCosetPairing H ρ φ (inductionDelta ρ v) = φ.val 1 v := by
  classical
  rw [inducedDualCosetPairing_apply, Finset.sum_eq_single (rightCoset H 1)]
  · rw [inducedDualCosetPairTerm_mk]
    have hd : (inductionDelta ρ v).val (1 : G) = v := by
      simpa using inductionDelta_apply_mem ρ v (1 : H)
    rw [hd]
  · intro q _ hq
    induction q using Quotient.inductionOn with
    | h g =>
      change rightCoset H g ≠ rightCoset H 1 at hq
      have hg : g ∉ H := by
        intro hg
        apply hq
        apply Quotient.sound
        apply QuotientGroup.rightRel_apply.mpr
        simpa using H.inv_mem hg
      change inducedDualCosetPairTerm H ρ (inductionDelta ρ v) φ (rightCoset H g) = 0
      rw [inducedDualCosetPairTerm_mk, inductionDelta_apply_not_mem ρ v g hg, map_zero]
  · simp

/-- The coset pairing is injective in the induced-covector argument. -/
theorem inducedDualCosetPairing_injective : Function.Injective (inducedDualCosetPairing H ρ) := by
  intro φ ψ hφψ
  apply Subtype.ext
  funext g
  apply LinearMap.ext
  intro v
  have he : inducedDualCosetPairing H ρ (induced H ρ.dual g φ) =
      inducedDualCosetPairing H ρ (induced H ρ.dual g ψ) := by
    rw [(inducedDualCosetPairing H ρ).isIntertwining,
      (inducedDualCosetPairing H ρ).isIntertwining, hφψ]
  have hv := congrArg (fun f : Module.Dual k (InducedSpace H ρ) => f (inductionDelta ρ v)) he
  rw [inducedDualCosetPairing_section_delta, inducedDualCosetPairing_section_delta] at hv
  change φ.val (1 * g) v = ψ.val (1 * g) v at hv
  simpa only [one_mul] using hv

/-- For finite-dimensional coefficients and finitely many cosets, the
actual coset pairing identifies induced duals with the dual of induction. -/
def inducedDualCosetEquiv [Module.Finite k W] :
    (induced H ρ.dual).Equiv (induced H ρ).dual := by
  let : Module.Finite k (InducedSpace H ρ) :=
    Module.Finite.equiv (inducedSpaceCosetEquiv H ρ).symm
  let : Module.Finite k (InducedSpace H ρ.dual) :=
    Module.Finite.equiv (inducedSpaceCosetEquiv H ρ.dual).symm
  have hd : Module.finrank k (InducedSpace H ρ.dual) =
      Module.finrank k (Module.Dual k (InducedSpace H ρ)) := by
    rw [Subspace.dual_finrank_eq, (inducedSpaceCosetEquiv H ρ.dual).finrank_eq,
      (inducedSpaceCosetEquiv H ρ).finrank_eq, Module.finrank_pi_fintype,
      Module.finrank_pi_fintype]
    simp only [Subspace.dual_finrank_eq]
  let i := inducedDualCosetPairing H ρ
  have hi : Function.Injective i := inducedDualCosetPairing_injective H ρ
  have hs : Function.Surjective i.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := k)
      (V := InducedSpace H ρ.dual) (V₂ := Module.Dual k (InducedSpace H ρ))
      hd (f := i.toLinearMap)).mp hi
  exact Representation.Equiv.mk (LinearEquiv.ofBijective i.toLinearMap ⟨hi, hs⟩)
    (fun g => i.isIntertwining' g)

end FiniteGeneralLinear
