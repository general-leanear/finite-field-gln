module

public import FiniteGeneralLinear.Whittaker.Patterns.PatternFourier
public import FiniteGeneralLinear.FiniteGroup.Jacquet.SplitKernel

/-! # Summing over a pattern by adjoining one root

The additive entry quotient splits by the elementary root group. Its
product coordinates identify a sum over the pattern with successive
sums over that root and over the pattern with the root removed.

## References

- Related root-pattern averaging: Carmon2023, §4.1, especially
§4.1.1 on extending characters of
  unipotent radicals; Math738Lectures, Chapter 6, Whittaker-vector construction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.RootPattern

variable {F : Type*} [Field F] [Finite F] {n : ℕ}
  (P : RootPattern n) (i j : Fin n) (hne : i ≠ j)
  (hij : P.Indecomposable i j) (hroot : P.rel i j)

/-- Factor a pattern-group element into one root parameter and an element of the pattern with that
root removed. -/
def rootProductEquiv : F × (P.remove i j hij).subgroup (F := F) ≃
    P.subgroup (F := F) := by
  let p : P.subgroup (F := F) →* Multiplicative F := P.entryHom i j hne hij
  let s : Multiplicative F →* P.subgroup (F := F) := P.rootSection i j hne hroot
  have hs : ∀ t, p (s t) = t := P.entryHom_rootSection i j hne hij hroot
  exact (Equiv.prodCongr (Multiplicative.ofAdd : F ≃ Multiplicative F)
    (P.entryKernelEquiv i j hne hij).symm.toEquiv).trans
      (splitKernelEquiv p s hs)

@[simp] theorem rootProductEquiv_apply (t : F)
    (u : (P.remove i j hij).subgroup (F := F)) :
    (P.rootProductEquiv i j hne hij hroot (t, u)).val = rootUnit i j hne t * u.val := rfl

include hroot in
theorem sum_remove_root {M : Type*} [AddCommMonoid M] (f : GeneralLinear n F → M) :
    letI := Fintype.ofFinite F
    letI := Fintype.ofFinite (P.subgroup (F := F))
    letI := Fintype.ofFinite ((P.remove i j hij).subgroup (F := F))
    ∑ g : P.subgroup (F := F), f g.val =
      ∑ t : F, ∑ u : (P.remove i j hij).subgroup (F := F),
        f (rootUnit i j hne t * u.val) := by
  let := Fintype.ofFinite F
  let := Fintype.ofFinite (P.subgroup (F := F))
  let := Fintype.ofFinite ((P.remove i j hij).subgroup (F := F))
  rw [← Equiv.sum_comp (P.rootProductEquiv i j hne hij hroot), Fintype.sum_prod_type]
  rfl

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The unnormalized sum of translates of a vector over the finite pattern subgroup. -/
def sumTranslate (π : Representation ℂ (GeneralLinear n F) V) (v : V) : V :=
  letI := Fintype.ofFinite (P.subgroup (F := F))
  ∑ g : P.subgroup (F := F), π g.val v

theorem sumTranslate_congr (Q : RootPattern n) (he : P = Q)
    (π : Representation ℂ (GeneralLinear n F) V) (v : V) :
    P.sumTranslate π v = Q.sumTranslate π v := congrArg (fun R => R.sumTranslate π v) he

include hroot in
theorem sumTranslate_remove_root (π : Representation ℂ (GeneralLinear n F) V) (v : V) :
    P.sumTranslate π v =
      letI := Fintype.ofFinite F
      ∑ t : F, π (rootUnit i j hne t) ((P.remove i j hij).sumTranslate π v) := by
  let := Fintype.ofFinite F
  let := Fintype.ofFinite (P.subgroup (F := F))
  let := Fintype.ofFinite ((P.remove i j hij).subgroup (F := F))
  rw [sumTranslate, P.sum_remove_root i j hne hij hroot (fun g => π g v)]
  simp only [sumTranslate, map_sum, π.map_mul, Module.End.mul_apply]

theorem sumTranslate_eq_self_of_no_roots (hP : ∀ i j, ¬ P.rel i j)
    (π : Representation ℂ (GeneralLinear n F) V) (v : V) : P.sumTranslate π v = v := by
  have hg (g : P.subgroup (F := F)) : g = 1 := by
    apply Subtype.ext
    apply Units.ext
    ext a b
    exact (P.mem_subgroup g.val).mp g.property a b (hP a b)
  let : Subsingleton (P.subgroup (F := F)) :=
    ⟨fun g h => (hg g).trans (hg h).symm⟩
  let : Unique (P.subgroup (F := F)) := ⟨⟨1⟩, hg⟩
  simp [sumTranslate, hg default]

end FiniteGeneralLinear.RootPattern
