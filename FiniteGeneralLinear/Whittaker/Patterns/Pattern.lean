module

public import FiniteGeneralLinear.Core.MatrixGroups
public import FiniteGeneralLinear.FiniteGroup.Representations.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.NoncommRing

/-! # Pattern subgroups over the finite field

Carmon's Definition 4.4: a closed collection of roots gives the
matrices
whose difference from the identity is supported on those roots. The
closure condition is transitivity of the root relation. This file also
computes the entries that cannot be written as a sum of two allowed roots;
their additive characters are the characters used during root exchange.

## References

- Carmon2023, Definition 4.4.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

/-- A transitive, irreflexive relation specifying the matrix entries allowed in a unipotent
pattern group. -/
structure RootPattern (n : ℕ) where
  /-- The relation recording which ordered coordinate pairs belong to the root pattern. -/
  rel : Fin n → Fin n → Prop
  trans : ∀ {i j k}, rel i j → rel j k → rel i k
  irrefl : ∀ i, ¬ rel i i

namespace RootPattern

@[ext] theorem ext {n : ℕ} {P Q : RootPattern n}
    (h : ∀ i j, P.rel i j ↔ Q.rel i j) : P = Q := by
  cases P
  cases Q
  congr
  funext i j
  exact propext (h i j)

variable {F : Type*} [Field F] {n : ℕ} (P : RootPattern n)

/-- The supported matrices are the nilpotent matrix algebra of the pattern. -/
def algebra : Submodule F (Matrix (Fin n) (Fin n) F) where
  carrier := {A | ∀ i j, ¬ P.rel i j → A i j = 0}
  zero_mem' := by intro i j hij; rfl
  add_mem' hA hB := by intro i j hij; simp only [Matrix.add_apply, hA i j hij, hB i j hij, add_zero]
  smul_mem' a A hA := by intro i j hij; simp only [Matrix.smul_apply, hA i j hij, smul_zero]

theorem algebra_mul {A B : Matrix (Fin n) (Fin n) F}
    (hA : A ∈ P.algebra) (hB : B ∈ P.algebra) : A * B ∈ P.algebra := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : P.rel i k
  · have hkj : ¬ P.rel k j := fun h => hij (P.trans hik h)
    rw [hB k j hkj, mul_zero]
  · rw [hA i k hik, zero_mul]

/-- Invertible matrices whose difference from the identity is supported on the root pattern. -/
def submonoid : Submonoid (GeneralLinear n F) where
  carrier := {g | g.val - 1 ∈ P.algebra}
  one_mem' := by simp [sub_self]
  mul_mem' := by
    intro g h hg hh
    change g.val * h.val - 1 ∈ P.algebra
    have he : g.val * h.val - 1 =
        (g.val - 1) + (h.val - 1) + (g.val - 1) * (h.val - 1) := by noncomm_ring
    rw [he]
    exact (P.algebra).add_mem ((P.algebra).add_mem hg hh) (P.algebra_mul hg hh)

variable [Finite F]

/-- The matrix pattern is a subgroup. Finite-field closure under products
also gives closure under inverses. -/
def subgroup : Subgroup (GeneralLinear n F) where
  toSubmonoid := P.submonoid
  inv_mem' := by
    intro g hg
    change g⁻¹ ∈ P.submonoid
    rw [← one_mul g⁻¹, ← pow_one g, ← pow_orderOf_eq_one g,
      ← pow_sub g (orderOf_pos g)]
    exact pow_mem hg (orderOf g - 1)

theorem mem_subgroup (g : GeneralLinear n F) :
    g ∈ P.subgroup ↔ ∀ i j, ¬ P.rel i j → g.val i j = if i = j then 1 else 0 := by
  change (∀ i j, ¬ P.rel i j → (g.val - 1) i j = 0) ↔ _
  simp only [Matrix.sub_apply, sub_eq_zero, Matrix.one_apply]

theorem subgroup_diagonal (g : P.subgroup (F := F)) (i : Fin n) : g.val.val i i = 1 := by
  simpa only [ite_true] using (P.mem_subgroup g.val).mp g.property i i (P.irrefl i)

theorem subgroup_le {Q : RootPattern n} (hPQ : ∀ i j, P.rel i j → Q.rel i j) :
    P.subgroup (F := F) ≤ Q.subgroup := by
  intro g hg
  apply (Q.mem_subgroup g).mpr
  intro i j hij
  exact (P.mem_subgroup g).mp hg i j (fun h => hij (hPQ i j h))

/-- A root has no intermediate vertex in the common pattern. -/
def Indecomposable (i j : Fin n) : Prop :=
  ∀ k, ¬ (P.rel i k ∧ P.rel k j)

omit [Finite F] in
theorem algebra_mul_entry_of_indecomposable {A B : Matrix (Fin n) (Fin n) F}
    (hA : A ∈ P.algebra) (hB : B ∈ P.algebra) (i j : Fin n)
    (hij : P.Indecomposable i j) : (A * B) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : P.rel i k
  · rw [hB k j (fun h => hij k ⟨hik, h⟩), mul_zero]
  · rw [hA i k hik, zero_mul]

/-- At these entries multiplication of pattern matrices is addition. -/
theorem subgroup_mul_entry (g h : P.subgroup (F := F)) (i j : Fin n) (hne : i ≠ j)
    (hij : P.Indecomposable i j) :
    (g * h).val.val i j = g.val.val i j + h.val.val i j := by
  have hg : g.val.val - 1 ∈ P.algebra := g.property
  have hh : h.val.val - 1 ∈ P.algebra := h.property
  have he : g.val.val * h.val.val =
      1 + (g.val.val - 1) + (h.val.val - 1) + (g.val.val - 1) * (h.val.val - 1) := by
    noncomm_ring
  change (g.val.val * h.val.val) i j = _
  rw [he]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_ne hne,
    P.algebra_mul_entry_of_indecomposable hg hh i j hij, sub_zero, zero_add, add_zero]

/-- Sum the matrix entries over the selected root positions `S`. -/
def rootSum (S : Finset (Fin n × Fin n)) (A : Matrix (Fin n) (Fin n) F) : F :=
  ∑ p ∈ S, A p.1 p.2

theorem rootSum_mul (S : Finset (Fin n × Fin n))
    (hS : ∀ p ∈ S, p.1 ≠ p.2 ∧ P.Indecomposable p.1 p.2)
    (g h : P.subgroup (F := F)) :
    rootSum S (g * h).val.val = rootSum S g.val.val + rootSum S h.val.val := by
  unfold rootSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  exact P.subgroup_mul_entry g h p.1 p.2 (hS p hp).1 (hS p hp).2

/-- The additive root-sum homomorphism on a pattern group, for a set of indecomposable roots. -/
def rootSumHom (S : Finset (Fin n × Fin n))
    (hS : ∀ p ∈ S, p.1 ≠ p.2 ∧ P.Indecomposable p.1 p.2) :
    P.subgroup (F := F) →* Multiplicative F where
  toFun g := Multiplicative.ofAdd (rootSum S g.val.val)
  map_one' := by
    change rootSum S (1 : Matrix (Fin n) (Fin n) F) = 0
    apply Finset.sum_eq_zero
    intro p hp
    exact Matrix.one_apply_ne (hS p hp).1
  map_mul' g h := P.rootSum_mul S hS g h

/-- The pattern-group character obtained by applying `ψ` to the sum over the selected
indecomposable roots. -/
def character (S : Finset (Fin n × Fin n))
    (hS : ∀ p ∈ S, p.1 ≠ p.2 ∧ P.Indecomposable p.1 p.2) (ψ : AddChar F ℂ) :
    Character ℂ (P.subgroup (F := F)) :=
  (ψ.toMonoidHom.comp (P.rootSumHom S hS)).toHomUnits

@[simp] theorem character_val (S : Finset (Fin n × Fin n))
    (hS : ∀ p ∈ S, p.1 ≠ p.2 ∧ P.Indecomposable p.1 p.2) (ψ : AddChar F ℂ)
    (g : P.subgroup (F := F)) :
    (P.character S hS ψ g : ℂ) = ψ (rootSum S g.val.val) := rfl

end RootPattern

end FiniteGeneralLinear
