module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.BlockDecomposition
public import FiniteGeneralLinear.ParabolicInduction.Blocks.BlockPermutations
public import FiniteGeneralLinear.FiniteGroup.Induction.InductionConjugation

/-! # Changing the coordinates of an ordered block induction

The proof of induction in stages uses the same ordered diagonal blocks
in several coordinate systems. Their permutation matrices conjugate the
actual parabolics and respect diagonal projection. Left translation of
induced functions gives the resulting equivalence.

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
  (e : (Σ i, Fin (D.size i)) ≃ Fin n)

/-- Keep the ordered block sizes and replace their coordinate map. -/
def recoordinate : BlockDecomposition n where
  length := D.length
  size := D.size
  coordinates := e

/-- The ambient coordinate permutation carrying the old block coordinates to the new ones. -/
def coordinatePermutation : Equiv.Perm (Fin n) := D.coordinates.symm.trans e

@[simp]
theorem coordinatePermutation_coordinates (i) (a : Fin (D.size i)) :
    D.coordinatePermutation e (D.coordinates ⟨i, a⟩) = e ⟨i, a⟩ := by
  simp [coordinatePermutation]

@[simp]
theorem recoordinate_index_permutation (x : Fin n) :
    (D.recoordinate e).index (D.coordinatePermutation e x) = D.index x := by
  change (e.symm (e (D.coordinates.symm x))).1 = (D.coordinates.symm x).1
  rw [Equiv.symm_apply_apply]

variable {F : Type*} [Field F]

/-- Conjugation by the permutation matrix implementing the change of block coordinates. -/
def coordinateConjugation : GeneralLinear n F ≃* GeneralLinear n F :=
  MulAut.conj (permutationMatrix (D.coordinatePermutation e))

theorem coordinateConjugation_entry (g : GeneralLinear n F) (x y : Fin n) :
    (D.coordinateConjugation e g).val
      (D.coordinatePermutation e x) (D.coordinatePermutation e y) = g.val x y := by
  change ((permutationMatrix (D.coordinatePermutation e)).val * g.val *
    ((permutationMatrix (D.coordinatePermutation e))⁻¹).val : Matrix _ _ F) _ _ = _
  rw [← map_inv permutationMatrix, permutationMatrix_conjugate]
  simp

theorem coordinateConjugation_mem_iff (g : GeneralLinear n F) :
    D.coordinateConjugation e g ∈ (D.recoordinate e).parabolic ↔ g ∈ D.parabolic := by
  constructor
  · intro hg x y hxy
    change (D.index y).val < (D.index x).val at hxy
    have h := hg (show (D.recoordinate e).index (D.coordinatePermutation e y) <
      (D.recoordinate e).index (D.coordinatePermutation e x) by
        change ((D.recoordinate e).index (D.coordinatePermutation e y)).val <
          ((D.recoordinate e).index (D.coordinatePermutation e x)).val
        simpa only [recoordinate_index_permutation] using hxy)
    simpa only [coordinateConjugation_entry] using h
  · intro hg x y hxy
    obtain ⟨x, rfl⟩ := (D.coordinatePermutation e).surjective x
    obtain ⟨y, rfl⟩ := (D.coordinatePermutation e).surjective y
    rw [coordinateConjugation_entry]
    apply hg
    change ((D.recoordinate e).index (D.coordinatePermutation e y)).val <
      ((D.recoordinate e).index (D.coordinatePermutation e x)).val at hxy
    change (D.index y).val < (D.index x).val
    simpa only [recoordinate_index_permutation] using hxy

/-- Identify the parabolic subgroups before and after changing the block coordinates. -/
def coordinateParabolicEquiv :
    D.parabolic (F := F) ≃* (D.recoordinate e).parabolic (F := F) where
  toFun g := ⟨D.coordinateConjugation e g.val,
    (D.coordinateConjugation_mem_iff e g.val).mpr g.property⟩
  invFun g := ⟨(D.coordinateConjugation e).symm g.val,
    (D.coordinateConjugation_mem_iff e _).mp (by simp)⟩
  left_inv g := Subtype.ext ((D.coordinateConjugation e).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((D.coordinateConjugation e).apply_symm_apply g.val)
  map_mul' g h := Subtype.ext ((D.coordinateConjugation e).map_mul g.val h.val)

theorem recoordinate_projection (g : D.parabolic (F := F)) :
    (D.recoordinate e).projection (D.coordinateParabolicEquiv e g) = D.projection g := by
  funext i
  apply Units.ext
  ext a b
  change (D.coordinateConjugation e g.val).val (e ⟨i, a⟩) (e ⟨i, b⟩) =
    g.val.val (D.coordinates ⟨i, a⟩) (D.coordinates ⟨i, b⟩)
  rw [← D.coordinatePermutation_coordinates e i a,
    ← D.coordinatePermutation_coordinates e i b, coordinateConjugation_entry]

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The source's coordinate change on the actual induced functions. -/
def recoordinateInductionEquiv (σ : Representation K (D.Levi (F := F)) V) :
    Representation.Equiv (D.induction σ) ((D.recoordinate e).induction σ) := by
  let E := D.recoordinate e
  let h := D.coordinateParabolicEquiv (F := F) e
  let τ := (σ.comp E.projection).comp h.toMonoidHom
  have hτ : τ = σ.comp D.projection := by
    apply MonoidHom.ext
    intro g
    change σ (E.projection (h g)) = σ (D.projection g)
    rw [recoordinate_projection]
  let t : Representation.Equiv τ (σ.comp D.projection) := by
    rw [hτ]
    exact Representation.Equiv.refl _
  let u := coindDomainEquiv h E.parabolic.subtype (σ.comp E.projection)
  let v := coindConjugation D.parabolic.subtype
    (permutationMatrix (D.coordinatePermutation e)) τ
  exact (u.trans (v.trans (coindEquiv D.parabolic.subtype t))).symm

end FiniteGeneralLinear.BlockDecomposition
