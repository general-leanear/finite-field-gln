module

public import FiniteGeneralLinear.FiniteGroup.Representations.Basic

/-!
# Induction and Frobenius reciprocity (§2.1)

For finite groups the thesis's induction is mathlib's coinduction: functions
`f` satisfying `f (h * g) = τ h (f g)`, with right translation by `G`.
These definitions and the reciprocity isomorphism also work for infinite groups.

## References

- Carmon2023, §2.1, Theorem 2.5 (Frobenius reciprocity) and Theorems
2.6–2.7 (Mackey theory);
  §3.1, Propositions 3.2–3.4; Moshe2008, §4.1.
-/

@[expose] public section

namespace FiniteGeneralLinear

open CategoryTheory

variable {k G V : Type*} [CommRing k] [Group G]
  [AddCommGroup V] [Module k V]

/-- The function space in Definition 2.4. -/
abbrev InducedSpace (H : Subgroup G) (τ : Representation k H V) :=
  Representation.coindV H.subtype τ

/-- Definition 2.4: induction with the thesis's right-translation convention. -/
abbrev induced (H : Subgroup G) (τ : Representation k H V) :=
  Representation.coind H.subtype τ

theorem mem_inducedSpace (H : Subgroup G) (τ : Representation k H V) (f : G → V) :
    f ∈ InducedSpace H τ ↔ ∀ (h : H) (g : G), f (h * g) = τ h (f g) := Iff.rfl

@[simp]
theorem induced_apply (H : Subgroup G) (τ : Representation k H V)
    (g x : G) (f : InducedSpace H τ) :
    ((induced H τ g f : InducedSpace H τ) : G → V) x = f.val (x * g) := rfl

/-- Bundled induction, for use with categorical representation morphisms. -/
noncomputable abbrev Ind (H : Subgroup G) (τ : Rep k H) : Rep k G := Rep.coind H.subtype τ

/-- Theorem 2.5: Frobenius reciprocity, as an actual linear equivalence. -/
noncomputable def frobeniusReciprocity (H : Subgroup G) (π : Rep k G) (τ : Rep k H) :
    (Rep.res H.subtype π ⟶ τ) ≃ₗ[k] (π ⟶ Ind H τ) :=
  Rep.resCoindHomEquiv H.subtype π τ

end FiniteGeneralLinear
