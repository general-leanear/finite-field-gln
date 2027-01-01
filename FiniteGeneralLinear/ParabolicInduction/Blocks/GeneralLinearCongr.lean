module

public import FiniteGeneralLinear.Core.MatrixGroups
public import FiniteGeneralLinear.FiniteGroup.Representations.RepresentationEquivalences

/-!
# Equality transport for the degree of a general linear group

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {F : Type*} [Field F] {m n p : ℕ}

/-- Relabel a matrix group along equality of its degree. -/
def generalLinearCongr (h : m = n) : GeneralLinear m F ≃* GeneralLinear n F := by
  subst n
  exact MulEquiv.refl _

@[simp]
theorem generalLinearCongr_rfl : generalLinearCongr (F := F) (rfl : n = n) = MulEquiv.refl _ := rfl

@[simp]
theorem generalLinearCongr_symm (h : m = n) :
    (generalLinearCongr (F := F) h).symm = generalLinearCongr h.symm := by subst n; rfl

@[simp]
theorem generalLinearCongr_trans (h : m = n) (h' : n = p) :
    (generalLinearCongr (F := F) h).trans (generalLinearCongr h') =
      generalLinearCongr (h.trans h') := by subst n; subst p; rfl

@[simp]
theorem generalLinearCongr_apply (h : m = n) (g : GeneralLinear m F) (a b : Fin m) :
    (generalLinearCongr h g).val (Fin.cast h a) (Fin.cast h b) = g.val a b := by
  subst n
  rfl

end FiniteGeneralLinear
