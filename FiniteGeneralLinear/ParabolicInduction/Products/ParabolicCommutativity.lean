module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.Transpose
public import FiniteGeneralLinear.ParabolicInduction.Products.NormalizedInduction
public import FiniteGeneralLinear.FiniteGroup.Induction.InductionCharacterComparison

/-!
# Commutativity of parabolic induction

Reversing the ordered blocks gives equivalent induction. For two blocks this is
Proposition 3.4. Transposition provides a bijection of the two parabolics which
preserves both ambient conjugacy classes and the inducing characters.

The coordinate formulation allows empty blocks. Normalization identifies the
reversed decomposition with its standard positive composition.

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.BlockDecomposition

variable {n : ℕ}

/-- Reverse the ordering of the coordinate blocks, keeping their internal coordinates. -/
abbrev reverse (D : BlockDecomposition n) : BlockDecomposition n where
  length := D.length
  size i := D.size i.rev
  coordinates := (Equiv.sigmaCongrLeft Fin.revPerm).trans D.coordinates

@[simp]
theorem reverse_coordinates (D : BlockDecomposition n) (i : Fin D.length)
    (a : Fin (D.size i.rev)) :
    D.reverse.coordinates ⟨i, a⟩ = D.coordinates ⟨i.rev, a⟩ := rfl

@[simp]
theorem reverse_index (D : BlockDecomposition n) (a : Fin n) :
    D.reverse.index a = (D.index a).rev := by
  change (Fin.revPerm (D.coordinates.symm a).1) = (D.coordinates.symm a).1.rev
  rfl

variable {F k : Type*} [Field F] [Field k] (D : BlockDecomposition n)

/-- Transposition exchanges the two opposite block parabolics. -/
theorem transpose_mem_reverse_iff (g : GeneralLinear n F) :
    generalLinearTranspose g ∈ D.reverse.parabolic ↔ g ∈ D.parabolic := by
  change (∀ ⦃i j⦄, D.reverse.index j < D.reverse.index i → g.val j i = 0) ↔
    (∀ ⦃i j⦄, D.index j < D.index i → g.val i j = 0)
  simp only [reverse_index]
  simp only [Fin.rev_lt_rev]
  exact ⟨fun h _ _ hij => h hij, fun h _ _ hij => h hij⟩

/-- The transpose bijection on the two parabolics. -/
def reverseParabolicEquiv : D.parabolic (F := F) ≃ D.reverse.parabolic (F := F) where
  toFun g := ⟨generalLinearTranspose g.val, (D.transpose_mem_reverse_iff g.val).mpr g.property⟩
  invFun g := ⟨generalLinearTranspose g.val, by
    apply (D.transpose_mem_reverse_iff _).mp
    simpa only [generalLinearTranspose_twice] using g.property⟩
  left_inv g := by apply Subtype.ext; exact generalLinearTranspose.symm_apply_apply g.val
  right_inv g := by apply Subtype.ext; exact generalLinearTranspose.apply_symm_apply g.val

@[simp]
theorem reverse_projection (g : D.parabolic (F := F)) (i) :
    D.reverse.projection (D.reverseParabolicEquiv g) i =
      generalLinearTranspose (D.projection g i.rev) := by
  apply Units.ext
  ext a b
  rfl

variable [Finite F] [CharZero k] [IsAlgClosed k]
  {V : Fin D.length → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, Module.Finite k (V i)]

/-- Proposition 3.4, with arbitrary ordered blocks and arbitrary finite-dimensional factors. -/
def inductionReverseEquiv
    (π : ∀ i, Representation k (GeneralLinear (D.size i) F) (V i)) :
    Representation.Equiv (D.induction (externalTensorFamily π))
      (D.reverse.induction (externalTensorFamily (fun i => π i.rev))) := by
  apply inducedEquivOfClassBijection _ _ _ _ D.reverseParabolicEquiv
  · intro g
    exact generalLinearTranspose_isConj g.val
  · intro g
    change (externalTensorFamily π).character (D.projection g) =
      (externalTensorFamily (fun i => π i.rev)).character
        (D.reverse.projection (D.reverseParabolicEquiv g))
    simp only [externalTensorFamily_character, reverse_projection,
      generalLinearTranspose_character]
    exact (Equiv.prod_comp Fin.revPerm (fun i => (π i).character (D.projection g i))).symm

end FiniteGeneralLinear.BlockDecomposition
