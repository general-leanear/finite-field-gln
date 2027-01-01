module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.UnipotentCoordinates
public import FiniteGeneralLinear.Whittaker.Patterns.Pattern

/-! # The radical as its actual matrix root pattern

For any ordered coordinate decomposition, entries strictly above the
diagonal blocks describe precisely the kernel of the Levi projection.

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.BlockDecomposition

variable {n : ℕ} (D : BlockDecomposition n)

/-- The unipotent root pattern consisting of entries strictly increasing the block index. -/
def upperPattern : RootPattern n where
  rel x y := D.index x < D.index y
  trans := lt_trans
  irrefl _ := lt_irrefl _

variable {F : Type*} [Field F] [Finite F]

/-- The upper-root pattern subgroup is the unipotent radical, realized as the kernel of the Levi
projection. -/
theorem upperPattern_subgroup :
    D.upperPattern.subgroup (F := F) = D.projection.ker.map D.parabolic.subtype := by
  ext g
  constructor
  · intro hg
    have he := (D.upperPattern.mem_subgroup g).mp hg
    have hp : g ∈ D.parabolic := by
      intro x y hxy
      have hne : x ≠ y := by rintro rfl; exact lt_irrefl _ hxy
      simpa only [ite_eq_right hne] using he x y (not_lt_of_gt hxy)
    refine ⟨⟨g, hp⟩, ?_, rfl⟩
    change D.projection ⟨g, hp⟩ = 1
    funext i
    apply Units.ext
    ext a b
    have hab := he (D.coordinates ⟨i, a⟩) (D.coordinates ⟨i, b⟩)
      (by simp [upperPattern])
    change g.val (D.coordinates ⟨i, a⟩) (D.coordinates ⟨i, b⟩) =
      (1 : Matrix (Fin (D.size i)) (Fin (D.size i)) F) a b
    simpa only [D.coordinates.injective.eq_iff, Sigma.mk.inj_iff, heq_eq_eq,
      true_and, Matrix.one_apply] using hab
  · rintro ⟨p, hp, rfl⟩
    apply (D.upperPattern.mem_subgroup p.val).mpr
    intro x y hxy
    rcases lt_or_eq_of_le (le_of_not_gt hxy) with hyx | heq
    · have hne : x ≠ y := by rintro rfl; exact lt_irrefl _ hyx
      simpa only [ite_eq_right hne] using p.property hyx
    · exact D.kernel_entry_same_block ⟨p, hp⟩ x y heq.symm

end FiniteGeneralLinear.BlockDecomposition
