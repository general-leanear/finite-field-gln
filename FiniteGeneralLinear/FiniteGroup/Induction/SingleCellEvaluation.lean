module

public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterSpaces
public import FiniteGeneralLinear.FiniteGroup.Induction.Induction
public import Mathlib.GroupTheory.DoubleCoset

/-! # Character eigenvectors in induction supported on one double coset

## References

- Math738Lectures, Theorem 6.10 and Corollary 6.12; related open-cell support: Lemma 6.3.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {H K : Subgroup G} (τ : Representation k H V) (χ : Character k K)

/-- A character eigenvector in an induced representation has two-sided covariance. -/
theorem inducedEigen_bicovariant (f : jacquet (induced H τ) K χ)
    (a : H) (b : K) (g : G) :
    f.val.val (a.val * g * b.val) = (χ b : k) • τ a (f.val.val g) := by
  have he := congrArg (fun t => t.val (a.val * g)) (f.property b)
  change f.val.val (a.val * g * b.val) = (χ b : k) • f.val.val (a.val * g) at he
  exact he.trans (congrArg (fun v => (χ b : k) • v) (f.val.property a g))

/-- The allowed value of a bi-equivariant function at a double-coset representative. -/
def characterCell (w : G) : Submodule k V where
  carrier := {v | ∀ a : H, ∀ b : K, a.val * w = w * b.val → τ a v = (χ b : k) • v}
  zero_mem' := by simp
  add_mem' := by intro v z hv hz a b he; simp [hv a b he, hz a b he]
  smul_mem' := by intro c v hv a b he; simp [hv a b he, smul_comm c (χ b : k)]

/-- Evaluate an induced character eigenvector at the selected double-coset representative. -/
def characterCellEvaluation (w : G) :
    jacquet (induced H τ) K χ →ₗ[k] characterCell τ χ w where
  toFun f := ⟨f.val.val w, fun a b he => by
    have hb := inducedEigen_bicovariant τ χ f 1 b w
    rw [← f.val.property a w, show H.subtype a = a.val from rfl, he]
    simpa only [Subgroup.coe_one, one_mul, τ.map_one, Module.End.one_apply] using hb⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem characterCell_independence (w : G) (v : characterCell τ χ w)
    (a a' : H) (b b' : K) (he : a.val * w * b.val = a'.val * w * b'.val) :
    (χ b : k) • τ a v.val = (χ b' : k) • τ a' v.val := by
  have hrel : ((a'⁻¹ * a : H) : G) * w = w * ((b' * b⁻¹ : K) : G) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    calc
      a'.val⁻¹ * a.val * w = a'.val⁻¹ * (a.val * w * b.val) * b.val⁻¹ := by group
      _ = a'.val⁻¹ * (a'.val * w * b'.val) * b.val⁻¹ := by rw [he]
      _ = w * (b'.val * b.val⁻¹) := by group
  have hv : τ a v.val = (χ (b' * b⁻¹) : k) • τ a' v.val := by
    have h := congrArg (τ a') (v.property (a'⁻¹ * a) (b' * b⁻¹) hrel)
    simpa using h
  rw [hv, smul_smul, χ.map_mul, χ.map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
  congr 1
  field_simp

/-- Chosen factors, used only on the indicated double coset. -/
def characterCellFactors (w g : G) (hg : g ∈ DoubleCoset.doubleCoset w H K) :
    {p : H × K // g = p.1.val * w * p.2.val} := by
  apply Classical.choice
  obtain ⟨a, ha, b, hb, he⟩ := DoubleCoset.mem_doubleCoset.mp hg
  exact ⟨⟨(⟨a, ha⟩, ⟨b, hb⟩), he⟩⟩

open Classical in
/-- Extend a vector on one double coset by subgroup covariance, setting the function to zero off
that coset. -/
def characterCellExtendFunction (w : G) (v : characterCell τ χ w) (g : G) : V :=
  if hg : g ∈ DoubleCoset.doubleCoset w H K then
    (χ (characterCellFactors w g hg).val.2 : k) •
      τ (characterCellFactors w g hg).val.1 v.val
  else 0

theorem characterCellExtend_at (w : G) (v : characterCell τ χ w) (a : H) (b : K) :
    characterCellExtendFunction τ χ w v (a.val * w * b.val) =
      (χ b : k) • τ a v.val := by
  classical
  have hg : a.val * w * b.val ∈ DoubleCoset.doubleCoset w H K :=
    DoubleCoset.mem_doubleCoset.mpr ⟨a, a.property, b, b.property, rfl⟩
  rw [characterCellExtendFunction, dite_eq_left hg]
  apply characterCell_independence
  exact (characterCellFactors w _ hg).property.symm

theorem characterCellExtend_covariant (w : G) (v : characterCell τ χ w)
    (a : H) (b : K) (g : G) :
    characterCellExtendFunction τ χ w v (a.val * g * b.val) =
      (χ b : k) • τ a (characterCellExtendFunction τ χ w v g) := by
  classical
  by_cases hg : g ∈ DoubleCoset.doubleCoset w H K
  · obtain ⟨⟨a', b'⟩, rfl⟩ := characterCellFactors w g hg
    have he : a.val * (a'.val * w * b'.val) * b.val =
        (a * a').val * w * (b' * b).val := by simp [mul_assoc]
    rw [he, characterCellExtend_at, characterCellExtend_at]
    simp only [χ.map_mul, Units.val_mul, τ.map_mul, Module.End.mul_apply,
      map_smul, mul_smul]
    exact smul_comm _ _ _
  · have hgg : a.val * g * b.val ∉ DoubleCoset.doubleCoset w H K := by
      intro hp
      obtain ⟨a', ha', b', hb', he⟩ := DoubleCoset.mem_doubleCoset.mp hp
      apply hg
      apply DoubleCoset.mem_doubleCoset.mpr
      refine ⟨a.val⁻¹ * a', H.mul_mem (H.inv_mem a.property) ha',
        b' * b.val⁻¹, K.mul_mem hb' (K.inv_mem b.property), ?_⟩
      calc
        g = a.val⁻¹ * (a.val * g * b.val) * b.val⁻¹ := by group
        _ = (a.val⁻¹ * a') * w * (b' * b.val⁻¹) := by rw [he]; group
    simp [characterCellExtendFunction, hg, hgg]

/-- Extend a compatible value by covariance on its cell and by zero elsewhere. -/
def characterCellExtend (w : G) (v : characterCell τ χ w) : jacquet (induced H τ) K χ :=
  ⟨⟨characterCellExtendFunction τ χ w v, fun a g => by
    simpa using characterCellExtend_covariant τ χ w v a 1 g⟩, fun b => by
    apply Subtype.ext
    funext g
    change characterCellExtendFunction τ χ w v (g * b.val) =
      (χ b : k) • characterCellExtendFunction τ χ w v g
    simpa using characterCellExtend_covariant τ χ w v 1 b g⟩

/-- Evaluation is an equivalence when all eigenfunctions are supported on one cell. -/
def singleCellEvaluationEquiv (w : G)
    (hs : ∀ f : jacquet (induced H τ) K χ, ∀ g : G,
      g ∉ DoubleCoset.doubleCoset w H K → f.val.val g = 0) :
    jacquet (induced H τ) K χ ≃ₗ[k] characterCell τ χ w :=
  LinearEquiv.ofBijective (characterCellEvaluation τ χ w) (by
    constructor
    · intro f f' he
      apply Subtype.ext
      apply Subtype.ext
      funext g
      by_cases hg : g ∈ DoubleCoset.doubleCoset w H K
      · obtain ⟨⟨a, b⟩, rfl⟩ := characterCellFactors w g hg
        rw [inducedEigen_bicovariant, inducedEigen_bicovariant]
        exact congrArg (fun v => (χ b : k) • τ a v) (congrArg Subtype.val he)
      · rw [hs f g hg, hs f' g hg]
    · intro v
      refine ⟨characterCellExtend τ χ w v, Subtype.ext ?_⟩
      change characterCellExtendFunction τ χ w v w = v.val
      simpa using characterCellExtend_at τ χ w v 1 1)

end FiniteGeneralLinear
