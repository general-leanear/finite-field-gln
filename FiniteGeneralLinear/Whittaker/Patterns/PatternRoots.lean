module

public import FiniteGeneralLinear.Whittaker.Patterns.Pattern
public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterExtension
public import Mathlib.LinearAlgebra.Matrix.Transvection

/-! # Removing and adjoining a root in a pattern subgroup

The entry at an indecomposable root is an additive quotient map. Its kernel
is the pattern with that root removed, and every matrix factors as a
kernel element times the corresponding elementary matrix. These are the
common subgroup and root factorizations used in Carmon's root
exchanges.

## References

- Related root-pattern subgroup construction: Carmon2023, §4.1,
especially §4.1.1;
  Math738Lectures, Chapter 6, Whittaker-vector construction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.RootPattern

variable {F : Type*} [Field F] {n : ℕ}

/-- The elementary unipotent matrix `1 + t Eᵢⱼ`, with inverse obtained by replacing `t` with
`-t`. -/
def rootUnit (i j : Fin n) (hne : i ≠ j) (t : F) : GeneralLinear n F where
  val := Matrix.transvection i j t
  inv := Matrix.transvection i j (-t)
  val_inv := by rw [Matrix.transvection_mul_transvection_same i j hne]; simp
  inv_val := by rw [Matrix.transvection_mul_transvection_same i j hne]; simp

@[simp] theorem rootUnit_zero (i j : Fin n) (hne : i ≠ j) : rootUnit i j hne (0 : F) = 1 := by
  apply Units.ext
  simp [rootUnit]

theorem rootUnit_add (i j : Fin n) (hne : i ≠ j) (t s : F) :
    rootUnit i j hne (t + s) = rootUnit i j hne t * rootUnit i j hne s := by
  apply Units.ext
  exact (Matrix.transvection_mul_transvection_same i j hne t s).symm

/-- The one-parameter root subgroup, with the additive field written multiplicatively. -/
def rootHom (i j : Fin n) (hne : i ≠ j) : Multiplicative F →* GeneralLinear n F where
  toFun t := rootUnit i j hne t.toAdd
  map_one' := rootUnit_zero i j hne
  map_mul' t s := rootUnit_add i j hne t.toAdd s.toAdd

theorem rootUnit_entry (i j : Fin n) (hne : i ≠ j) (t : F) (a b : Fin n) :
    (rootUnit i j hne t).val a b =
      (if a = b then 1 else 0) + if i = a ∧ j = b then t else 0 := by
  simp only [rootUnit, Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]

theorem rootHom_injective (i j : Fin n) (hne : i ≠ j) :
    Function.Injective (rootHom (F := F) i j hne) := by
  intro t s he
  have hh := congrArg (fun g : GeneralLinear n F => g.val i j) he
  apply (Multiplicative.toAdd : Multiplicative F ≃ F).injective
  simpa [rootHom, rootUnit_entry, hne] using hh

variable (P : RootPattern n)

/-- Removing a root that has no decomposition preserves closure. -/
def remove (i j : Fin n) (hij : P.Indecomposable i j) : RootPattern n where
  rel a b := P.rel a b ∧ ¬ (a = i ∧ b = j)
  trans := by
    intro a b d hab hbd
    refine ⟨P.trans hab.1 hbd.1, ?_⟩
    rintro ⟨rfl, rfl⟩
    exact hij b ⟨hab.1, hbd.1⟩
  irrefl a := fun h => P.irrefl a h.1

variable [Finite F]

theorem rootUnit_mem (i j : Fin n) (hne : i ≠ j) (hij : P.rel i j) (t : F) :
    rootUnit i j hne t ∈ P.subgroup := by
  apply (P.mem_subgroup _).mpr
  intro a b hab
  rw [rootUnit_entry]
  have hne' : ¬ (i = a ∧ j = b) := by rintro ⟨rfl, rfl⟩; exact hab hij
  rw [ite_eq_right hne', add_zero]

theorem mem_remove (i j : Fin n) (hij : P.Indecomposable i j) (hne : i ≠ j)
    (g : GeneralLinear n F) :
    g ∈ (P.remove i j hij).subgroup ↔ g ∈ P.subgroup ∧ g.val i j = 0 := by
  rw [mem_subgroup, mem_subgroup]
  constructor
  · intro hg
    refine ⟨fun a b hab => hg a b (fun h => hab h.1), ?_⟩
    have he := hg i j (by simp [remove])
    simpa only [ite_eq_right hne] using he
  · rintro ⟨hg, he⟩ a b hab
    by_cases hroot : a = i ∧ b = j
    · rcases hroot with ⟨rfl, rfl⟩
      simpa only [ite_eq_right hne] using he
    · exact hg a b (fun h => hab ⟨h, hroot⟩)

/-- Extract an indecomposable root entry as a homomorphism from the pattern group to the additive
field. -/
def entryHom (i j : Fin n) (hne : i ≠ j) (hij : P.Indecomposable i j) :
    P.subgroup (F := F) →* Multiplicative F where
  toFun g := Multiplicative.ofAdd (g.val.val i j)
  map_one' := by
    change (1 : Matrix (Fin n) (Fin n) F) i j = 0
    exact Matrix.one_apply_ne hne
  map_mul' g h := P.subgroup_mul_entry g h i j hne hij

theorem entryHom_rootUnit (i j : Fin n) (hne : i ≠ j)
    (hij : P.Indecomposable i j) (hroot : P.rel i j) (t : F) :
    P.entryHom i j hne hij ⟨rootUnit i j hne t, P.rootUnit_mem i j hne hroot t⟩ =
      Multiplicative.ofAdd t := by
  change (rootUnit i j hne t).val i j = t
  simp [rootUnit_entry, hne]

/-- Clear the root entry by multiplying by the elementary matrix of
parameter `-g_ij`, then factor off the elementary matrix on the right.
-/
theorem factor_remove_root (i j : Fin n) (hne : i ≠ j)
    (hij : P.Indecomposable i j) (hroot : P.rel i j) (g : P.subgroup (F := F)) :
    ∃ u : (P.remove i j hij).subgroup (F := F),
      g.val = u.val * rootUnit i j hne (g.val.val i j) := by
  let t := g.val.val i j
  let x : P.subgroup (F := F) := ⟨rootUnit i j hne (-t), P.rootUnit_mem i j hne hroot (-t)⟩
  have hg : (g * x).val ∈ (P.remove i j hij).subgroup := by
    rw [P.mem_remove i j hij hne]
    refine ⟨(g * x).property, ?_⟩
    have he := congrArg Multiplicative.toAdd ((P.entryHom i j hne hij).map_mul g x)
    change (g * x).val.val i j = _ at he
    rw [P.entryHom_rootUnit i j hne hij hroot (-t)] at he
    change (g * x).val.val i j = t + -t at he
    simpa only [add_neg_cancel] using he
  refine ⟨⟨(g * x).val, hg⟩, ?_⟩
  change g.val = (g.val * rootUnit i j hne (-t)) * rootUnit i j hne t
  rw [mul_assoc, ← rootUnit_add, neg_add_cancel, rootUnit_zero, mul_one]

theorem remove_le (i j : Fin n) (hij : P.Indecomposable i j) :
    (P.remove i j hij).subgroup (F := F) ≤ P.subgroup :=
  (P.remove i j hij).subgroup_le (fun _ _ h => h.1)

/-- The removed-root pattern is the kernel of the additive root entry,
so every element of the larger pattern normalizes it.
-/
theorem conjugate_mem_remove (i j : Fin n) (hne : i ≠ j) (hij : P.Indecomposable i j)
    (x : P.subgroup (F := F)) (u : (P.remove i j hij).subgroup (F := F)) :
    x.val⁻¹ * u.val * x.val ∈ (P.remove i j hij).subgroup := by
  let u' : P.subgroup (F := F) := ⟨u.val, P.remove_le i j hij u.property⟩
  have hu : P.entryHom i j hne hij u' = 1 := by
    change u.val.val i j = 0
    exact ((P.mem_remove i j hij hne u.val).mp u.property).2
  have he : P.entryHom i j hne hij (x⁻¹ * u' * x) = 1 := by
    rw [map_mul, map_mul, map_inv, hu, mul_one, inv_mul_cancel]
  rw [P.mem_remove i j hij hne]
  refine ⟨(x⁻¹ * u' * x).property, ?_⟩
  exact congrArg Multiplicative.toAdd he

theorem preservesCharacter_remove (i j : Fin n) (hne : i ≠ j) (hij : P.Indecomposable i j)
    (χ : Character ℂ ((P.remove i j hij).subgroup (F := F)))
    (η : Character ℂ (P.subgroup (F := F)))
    (hχ : ∀ u, η (Subgroup.inclusion (P.remove_le i j hij) u) = χ u)
    (x : P.subgroup (F := F)) :
    PreservesCharacter ((P.remove i j hij).subgroup) χ x.val :=
  preservesCharacter_of_extension _ _ (P.remove_le i j hij) χ η hχ
    (P.conjugate_mem_remove i j hne hij) x

end FiniteGeneralLinear.RootPattern
