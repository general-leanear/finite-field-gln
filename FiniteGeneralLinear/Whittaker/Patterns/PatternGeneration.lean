module

public import FiniteGeneralLinear.Whittaker.Patterns.PatternCoordinates
public import FiniteGeneralLinear.Whittaker.Patterns.PatternRoots
public import FiniteGeneralLinear.FiniteGroup.Jacquet.Jacquet

/-! # Elementary generators of a finite-field pattern subgroup

Remove an indecomposable root, clear its matrix entry, and induct on the
number of allowed roots. This gives a generator criterion for Jacquet
vectors in the concrete pattern subgroups.

## References

- Related root-subgroup generation: Carmon2023, §4.1, root subgroups
and pattern subgroups;
  Math738Lectures, Chapter 6, Whittaker-vector construction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.RootPattern

variable {n : ℕ} (P : RootPattern n)

/-- The finite set of ordered coordinate pairs belonging to the root pattern. -/
def roots : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun p => P.rel p.1 p.2

@[simp] theorem mem_roots (i j : Fin n) : (i, j) ∈ P.roots ↔ P.rel i j := by
  classical
  simp [roots]

theorem exists_indecomposable (h : P.roots.Nonempty) :
    ∃ i j, P.rel i j ∧ P.Indecomposable i j := by
  classical
  obtain ⟨p, hp, hmin⟩ := P.roots.exists_min_image
    (fun p => (P.canonicalGrade p.2).val - (P.canonicalGrade p.1).val) h
  refine ⟨p.1, p.2, (P.mem_roots _ _).mp hp, ?_⟩
  intro z ⟨hxz, hzy⟩
  have hm := hmin (z, p.2) ((P.mem_roots _ _).mpr hzy)
  dsimp only at hm
  have hx := P.canonicalGrade_strict _ _ hxz
  have hy := P.canonicalGrade_strict _ _ hzy
  change (P.canonicalGrade p.1).val < (P.canonicalGrade z).val at hx
  change (P.canonicalGrade z).val < (P.canonicalGrade p.2).val at hy
  omega

theorem remove_roots_card_lt {i j : Fin n} (hi : P.Indecomposable i j)
    (hr : P.rel i j) : (P.remove i j hi).roots.card < P.roots.card := by
  classical
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y⟩ h
    exact (P.mem_roots _ _).mpr (((P.remove i j hi).mem_roots _ _).mp h).1
  · intro he
    have h := (P.mem_roots i j).mpr hr
    rw [← he] at h
    have hh := ((P.remove i j hi).mem_roots i j).mp h
    exact hh.2 ⟨rfl, rfl⟩

variable {F : Type*} [Field F] [Finite F]

theorem induction_on (C : GeneralLinear n F → Prop)
    (hone : C 1) (hmul : ∀ g h, C g → C h → C (g * h))
    (hroot : ∀ i j (hij : P.rel i j) (t : F),
      C (rootUnit i j (fun he => P.irrefl i (he ▸ hij)) t))
    (u : P.subgroup (F := F)) : C u.val := by
  classical
  induction hcard : P.roots.card using Nat.strong_induction_on generalizing P with
  | h d ih =>
    by_cases hp : P.roots.Nonempty
    · obtain ⟨i, j, hr, hi⟩ := P.exists_indecomposable hp
      have hne : i ≠ j := fun he => P.irrefl i (he ▸ hr)
      obtain ⟨v, hv⟩ := P.factor_remove_root i j hne hi hr u
      rw [hv]
      apply hmul
      · apply ih (P.remove i j hi).roots.card
          (hcard ▸ P.remove_roots_card_lt hi hr) (P.remove i j hi)
        · intro x y hxy t
          exact hroot x y hxy.1 t
        · rfl
      · exact hroot i j hr _
    · have hu : u.val = 1 := by
        apply Units.ext
        ext i j
        exact (P.mem_subgroup _).mp u.property i j
          (fun h => hp ⟨(i, j), (P.mem_roots _ _).mpr h⟩)
      simpa only [hu] using hone

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem mem_jacquet_of_roots (π : Representation ℂ (GeneralLinear n F) V)
    (χ : Character ℂ (P.subgroup (F := F))) (v : V)
    (hv : ∀ i j (hij : P.rel i j) (t : F),
      π (rootUnit i j (fun he => P.irrefl i (he ▸ hij)) t) v =
        (χ ⟨rootUnit i j (fun he => P.irrefl i (he ▸ hij)) t,
          P.rootUnit_mem i j (fun he => P.irrefl i (he ▸ hij)) hij t⟩ : ℂ) • v) :
    v ∈ jacquet π P.subgroup χ := by
  intro u
  have h : ∃ hu : u.val ∈ P.subgroup, π u.val v = (χ ⟨u.val, hu⟩ : ℂ) • v := by
    apply P.induction_on
      (fun g => ∃ hg : g ∈ P.subgroup, π g v = (χ ⟨g, hg⟩ : ℂ) • v)
      ?_ ?_ ?_ u
    · refine ⟨P.subgroup.one_mem, ?_⟩
      change π 1 v = (χ 1 : ℂ) • v
      simp
    · rintro g h ⟨hgm, hg⟩ ⟨hhm, hh⟩
      refine ⟨P.subgroup.mul_mem hgm hhm, ?_⟩
      rw [map_mul, Module.End.mul_apply, hh, map_smul, hg, smul_smul]
      change _ = (χ (⟨g, hgm⟩ * ⟨h, hhm⟩) : ℂ) • v
      rw [map_mul, Units.val_mul, mul_comm]
    · intro i j hij t
      exact ⟨P.rootUnit_mem i j _ hij t, hv i j hij t⟩
  exact h.choose_spec

end FiniteGeneralLinear.RootPattern
