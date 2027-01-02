module

public import FiniteGeneralLinear.FiniteGroup.Mackey.Mackey
public import Mathlib.GroupTheory.DoubleCoset

/-!
# Algebraic Mackey decomposition (Theorem 2.6)

The double-coset stabilizer is represented by pairs `(a,b)` with `a g = g b`.
Its first projection identifies it with `K ∩ g H g⁻¹`. This representation
avoids transporting subgroup membership through conjugation in every formula.
For finite groups, the product of the intertwining spaces below is the finite
direct sum in the thesis. We use the `K\G/H` orientation of Theorem 2.7.

## References

- Carmon2023, §2.1, Theorem 2.6 (algebraic Mackey decomposition);
Math738Lectures, Chapter 2,
  “Harmonic analysis for finite groups.”
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (H K : Subgroup G)

/-- The group of pairs implementing the double-coset stabilizer. -/
def doubleCosetStabilizer (g : G) : Subgroup (K × H) where
  carrier := {p | (p.1 : G) * g = g * p.2}
  one_mem' := by simp
  mul_mem' := by
    intro p q hp hq
    change ((p.1 : G) * q.1) * g = g * ((p.2 : G) * q.2)
    rw [mul_assoc, hq, ← mul_assoc, hp, mul_assoc]
  inv_mem' := by
    intro p hp
    change (p.1 : G)⁻¹ * g = g * (p.2 : G)⁻¹
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← hp, inv_mul_cancel_left]

/-- The usual intersection subgroup `K ∩ g H g⁻¹`. -/
def conjugateIntersection (g : G) : Subgroup G :=
  K ⊓ H.comap (MulAut.conj g⁻¹).toMonoidHom

theorem stabilizer_conjugate_eq (g : G) (p : doubleCosetStabilizer H K g) :
    g⁻¹ * (p.val.1 : G) * g = p.val.2 := by
  simpa [mul_assoc] using congrArg (fun x => g⁻¹ * x) p.property

/-- The stabilizer-pair coordinates identify with the usual Mackey intersection. -/
def stabilizerIntersectionEquiv (g : G) :
    doubleCosetStabilizer H K g ≃* conjugateIntersection H K g where
  toFun p := ⟨p.val.1, p.val.1.property, by
    change (MulAut.conj g⁻¹) (p.val.1 : G) ∈ H
    simp only [MulAut.conj_apply, inv_inv]
    rw [stabilizer_conjugate_eq]
    exact p.val.2.property⟩
  invFun a := ⟨(⟨a.val, a.property.1⟩, ⟨g⁻¹ * a.val * g, by
    have h := a.property.2
    change (MulAut.conj g⁻¹) a.val ∈ H at h
    simpa only [MulAut.conj_apply, inv_inv] using h⟩), by
    change a.val * g = g * (g⁻¹ * a.val * g)
    group⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact Subtype.ext (stabilizer_conjugate_eq H K g p)
  right_inv a := rfl
  map_mul' p q := Subtype.ext rfl

variable {H K}

/-- A representative, with the quotient type kept explicit in downstream expressions. -/
noncomputable def cosetRepresentative (q : DoubleCoset.Quotient (K : Set G) H) : G :=
  q.out

/-- The source action on the intersection group, in stabilizer-pair coordinates. -/
def stabilizerSource (ρ : Representation k H V) (g : G) :
    Representation k (doubleCosetStabilizer H K g) V :=
  ρ.comp ((MonoidHom.snd K H).comp (doubleCosetStabilizer H K g).subtype)

/-- The target action on the intersection group. -/
def stabilizerTarget (τ : Representation k K W) (g : G) :
    Representation k (doubleCosetStabilizer H K g) W :=
  τ.comp ((MonoidHom.fst K H).comp (doubleCosetStabilizer H K g).subtype)

/-- The intertwining space for the two stabilizer representations attached to a double-coset
representative. -/
abbrev MackeyFiber (ρ : Representation k H V) (τ : Representation k K W) (g : G) :=
  (stabilizerSource (K := K) ρ g).IntertwiningMap (stabilizerTarget (H := H) τ g)

theorem fiber_independence (ρ : Representation k H V) (τ : Representation k K W)
    (g : G) (L : MackeyFiber ρ τ g) (a a' : K) (b b' : H)
    (h : (a : G) * g * b = (a' : G) * g * b') :
    τ a ∘ₗ L.toLinearMap ∘ₗ ρ b = τ a' ∘ₗ L.toLinearMap ∘ₗ ρ b' := by
  have hrel : ((a'⁻¹ * a : K) : G) * g = g * ((b' * b⁻¹ : H) : G) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    calc
      (a' : G)⁻¹ * a * g = (a' : G)⁻¹ * ((a : G) * g * b) * (b : G)⁻¹ := by group
      _ = (a' : G)⁻¹ * ((a' : G) * g * b') * (b : G)⁻¹ := by rw [h]
      _ = g * ((b' : G) * (b : G)⁻¹) := by group
  ext v
  have hs := congrArg (fun f : V →ₗ[k] W => f (ρ b v))
    (L.isIntertwining' (⟨(a'⁻¹ * a, b' * b⁻¹), hrel⟩ : doubleCosetStabilizer H K g))
  change L (ρ (b' * b⁻¹) (ρ b v)) = τ (a'⁻¹ * a) (L (ρ b v)) at hs
  have he := congrArg (τ a') hs
  simpa using he.symm

/-- Choose subgroup factors expressing `g` in terms of its selected double-coset representative. -/
noncomputable def cosetFactorization (H K : Subgroup G) (g : G) :
    {p : K × H // g = (p.1 : G) * (cosetRepresentative (DoubleCoset.mk K H g)) * p.2} := by
  apply Classical.choice
  obtain ⟨a, ha, b, hb, h⟩ := DoubleCoset.eq.mp (DoubleCoset.out_eq' (DoubleCoset.mk K H g))
  exact ⟨⟨(⟨a, ha⟩, ⟨b, hb⟩), h⟩⟩

/-- Evaluation on chosen representatives of the double cosets. -/
noncomputable def kernelValues (ρ : Representation k H V) (τ : Representation k K W) :
    MackeyKernel ρ τ →ₗ[k]
      (∀ q : DoubleCoset.Quotient (K : Set G) H, MackeyFiber ρ τ (cosetRepresentative q)) where
  toFun T q :=
    { toLinearMap := T.val (cosetRepresentative q)
      isIntertwining' := by
        intro p
        exact (MackeyKernel.stabilizer_relation T p.val.1 p.val.2
          (cosetRepresentative q) p.property).symm }
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

/-- Extend stabilizer intertwiners on double-coset representatives to a function on the whole
group. -/
noncomputable def extendKernelFunction
    (ρ : Representation k H V) (τ : Representation k K W)
    (L : ∀ q : DoubleCoset.Quotient (K : Set G) H, MackeyFiber ρ τ (cosetRepresentative q))
    (g : G) : V →ₗ[k] W :=
  τ (cosetFactorization H K g).val.1 ∘ₗ (L (DoubleCoset.mk K H g)).toLinearMap ∘ₗ
    ρ (cosetFactorization H K g).val.2

theorem extendKernelFunction_at
    (ρ : Representation k H V) (τ : Representation k K W)
    (L : ∀ q : DoubleCoset.Quotient (K : Set G) H, MackeyFiber ρ τ (cosetRepresentative q))
    (q : DoubleCoset.Quotient (K : Set G) H) (a : K) (b : H) :
    extendKernelFunction ρ τ L ((a : G) * (cosetRepresentative q) * b) =
      τ a ∘ₗ (L q).toLinearMap ∘ₗ ρ b := by
  have hq : DoubleCoset.mk K H ((a : G) * (cosetRepresentative q) * b) = q := by
    simpa only [DoubleCoset.mk_mul_mem, DoubleCoset.mk_mem_mul,
      cosetRepresentative] using DoubleCoset.out_eq' q
  have hL := congrArg (fun q => (L q).toLinearMap) hq
  unfold extendKernelFunction
  rw [hL]
  apply fiber_independence
  have hf := (cosetFactorization H K ((a : G) * (cosetRepresentative q) * b)).property
  simpa only [hq] using hf.symm

/-- Extend compatible values on representatives to an equivariant kernel. -/
noncomputable def extendKernel
    (ρ : Representation k H V) (τ : Representation k K W)
    (L : ∀ q : DoubleCoset.Quotient (K : Set G) H, MackeyFiber ρ τ (cosetRepresentative q)) :
    MackeyKernel ρ τ := by
  refine ⟨extendKernelFunction ρ τ L, ?_⟩
  intro a b g
  let q := DoubleCoset.mk K H g
  obtain ⟨⟨a', b'⟩, hg⟩ := cosetFactorization H K g
  change g = (a' : G) * (cosetRepresentative q) * b' at hg
  have hab : (a : G) * g * b = ((a * a' : K) : G) * (cosetRepresentative q) * (b' * b : H) := by
    rw [hg]
    simp [mul_assoc]
  rw [hab, extendKernelFunction_at, hg, extendKernelFunction_at]
  ext v
  simp

/-- Decompose equivariant kernels into the intertwining spaces of the stabilizers. -/
noncomputable def kernelDecomposition (ρ : Representation k H V) (τ : Representation k K W) :
    MackeyKernel ρ τ ≃ₗ[k]
      (∀ q : DoubleCoset.Quotient (K : Set G) H, MackeyFiber ρ τ (cosetRepresentative q)) where
  toLinearMap := kernelValues ρ τ
  invFun := extendKernel ρ τ
  left_inv := by
    intro T
    apply Subtype.ext
    funext g
    change τ (cosetFactorization H K g).val.1 ∘ₗ
      T.val (cosetRepresentative (DoubleCoset.mk K H g)) ∘ₗ
        ρ (cosetFactorization H K g).val.2 = T.val g
    rw [← T.property]
    exact congrArg T.val (cosetFactorization H K g).property.symm
  right_inv := by
    intro L
    funext q
    apply Representation.IntertwiningMap.ext
    change extendKernelFunction ρ τ L (cosetRepresentative q) = (L q).toLinearMap
    have h := extendKernelFunction_at ρ τ L q 1 1
    simpa [Module.End.one_eq_id] using h

/-- Theorem 2.6, in double-coset stabilizer coordinates. -/
noncomputable def mackeyAlgebraic [Fintype G] [Fintype H] [CharZero k]
    (ρ : Representation k H V) (τ : Representation k K W) :
    (induced H ρ).IntertwiningMap (induced K τ) ≃ₗ[k]
      (∀ q : DoubleCoset.Quotient (K : Set G) H, MackeyFiber ρ τ (cosetRepresentative q)) :=
  (mackeyGeometric ρ τ).trans (kernelDecomposition ρ τ)

end FiniteGeneralLinear
