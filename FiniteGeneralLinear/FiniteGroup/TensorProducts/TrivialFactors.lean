module

public import FiniteGeneralLinear.FiniteGroup.Representations.RepresentationEquivalences

/-!
# Relabelling product groups and removing trivial factors

## References

- Related degree-zero factor removal in parabolic induction:
Carmon2023, §3.1, Propositions
  3.2–3.4; Theorem 3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

/-- Reindex a dependent product of groups. -/
def piGroupReindex {I J : Type*} (G : J → Type*) [∀ j, Group (G j)] (e : I ≃ J) :
    (∀ i, G (e i)) ≃* (∀ j, G j) where
  toEquiv := Equiv.piCongrLeft G e
  map_mul' f g := by
    funext j
    obtain ⟨i, rfl⟩ := e.surjective j
    simp

@[simp]
theorem piGroupReindex_apply {I J : Type*} (G : J → Type*) [∀ j, Group (G j)] (e : I ≃ J)
    (f : ∀ i, G (e i)) (i) : piGroupReindex G e f (e i) = f i :=
  Equiv.piCongrLeft_apply_apply G e f i

/-- Discard a family of trivial group factors. -/
def piSubtypeGroupEquiv {I : Type*} (G : I → Type*) [∀ i, Group (G i)]
    (p : I → Prop) (hG : ∀ i, ¬ p i → Subsingleton (G i)) :
    (∀ i, G i) ≃* (∀ i : {i // p i}, G i.val) := by
  classical
  exact
    { toFun := fun g i => g i.val
      invFun := fun g i => if hi : p i then g ⟨i, hi⟩ else 1
      left_inv := by
        intro g
        funext i
        change (if _ : p i then g i else 1) = g i
        split_ifs with hi
        · rfl
        · exact (hG i hi).elim _ _
      right_inv := by intro g; funext i; simp [i.property]
      map_mul' := fun _ _ => rfl }

@[simp]
theorem piSubtypeGroupEquiv_apply {I : Type*} (G : I → Type*) [∀ i, Group (G i)]
    (p : I → Prop) (hG : ∀ i, ¬ p i → Subsingleton (G i)) (g : ∀ i, G i) (i : {i // p i}) :
    piSubtypeGroupEquiv G p hG g i = g i.val := rfl

@[simp]
theorem piSubtypeGroupEquiv_symm_apply {I : Type*} (G : I → Type*) [∀ i, Group (G i)]
    (p : I → Prop) (hG : ∀ i, ¬ p i → Subsingleton (G i))
    (g : ∀ i : {i // p i}, G i.val) (i : {i // p i}) :
    (piSubtypeGroupEquiv G p hG).symm g i.val = g i := by
  have h := congrFun ((piSubtypeGroupEquiv G p hG).apply_symm_apply g) i
  exact h

end FiniteGeneralLinear
