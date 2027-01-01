module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.BlockFlags
public import Mathlib.Logic.Equiv.Fintype

/-!
# Ordered blocks specified by labels on coordinates

A finite coordinate set with ordered labels determines a block
decomposition: the blocks are its label fibers. An explicit enumeration
of the ambient coordinates transports the resulting parabolic to the
usual matrix general-linear group. Empty label fibers are allowed.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.BlockDecomposition

variable {ι : Type*} [Fintype ι] {n l : ℕ}
  (label : ι → Fin l) (e : ι ≃ Fin n)

/-- The ordered blocks are the fibers of the given coordinate labels. -/
def ofLabels : BlockDecomposition n where
  length := l
  size i := Fintype.card {x // label x = i}
  coordinates := (Equiv.sigmaCongrRight (fun i =>
    (Fintype.equivFin {x // label x = i}).symm)).trans ((Equiv.sigmaFiberEquiv label).trans e)

/-- Enumerating a label fiber and then its block gives the specified
ambient coordinate. -/
theorem ofLabels_coordinates (i : Fin l) (x : {x // label x = i}) :
    (ofLabels label e).coordinates ⟨i, (Fintype.equivFin {x // label x = i}) x⟩ = e x.val := by
  change e (((Fintype.equivFin {x // label x = i}).symm
    ((Fintype.equivFin {x // label x = i}) x)).val) = e x.val
  rw [Equiv.symm_apply_apply]

/-- The block index in the enumerated coordinates is the original label. -/
theorem ofLabels_index (x : ι) : (ofLabels label e).index (e x) = label x := by
  let a := Fintype.equivFin {y // label y = label x} ⟨x, rfl⟩
  have he : (ofLabels label e).coordinates ⟨label x, a⟩ = e x := by
    change e (((Fintype.equivFin {y // label y = label x}).symm
      ((Fintype.equivFin {y // label y = label x}) ⟨x, rfl⟩)).val) = e x
    rw [Equiv.symm_apply_apply]
  rw [← he]
  exact (ofLabels label e).index_coordinates (label x) a

variable {F : Type*} [Field F]

/-- The Levi projection reads the matrix entries in the original label
fiber, independently of the finite enumeration chosen for that block. -/
theorem ofLabels_projection_entry (g : (ofLabels label e).parabolic (F := F))
    (i : Fin l) (x y : {x // label x = i}) :
    ((ofLabels label e).projection g i).val
        ((Fintype.equivFin {x // label x = i}) x)
        ((Fintype.equivFin {x // label x = i}) y) = g.val.val (e x.val) (e y.val) := by
  change g.val.val ((ofLabels label e).coordinates ⟨i, _⟩)
    ((ofLabels label e).coordinates ⟨i, _⟩) = _
  rw [ofLabels_coordinates, ofLabels_coordinates]

/-- The parabolic consists of matrices upper triangular in the original
ordered labels, independently of the ambient enumeration. -/
theorem mem_ofLabels_parabolic (g : GeneralLinear n F) :
    g ∈ (ofLabels label e).parabolic ↔
      ∀ c d, label d < label c → g.val (e c) (e d) = 0 := by
  constructor
  · intro hg c d hcd
    apply hg
    change ((ofLabels label e).index (e d)).val < ((ofLabels label e).index (e c)).val
    rw [ofLabels_index, ofLabels_index]
    exact hcd
  · intro hg x y hxy
    obtain ⟨c, rfl⟩ := e.surjective x
    obtain ⟨d, rfl⟩ := e.surjective y
    apply hg c d
    change ((ofLabels label e).index (e d)).val < ((ofLabels label e).index (e c)).val at hxy
    rw [ofLabels_index, ofLabels_index] at hxy
    exact hxy

end FiniteGeneralLinear.BlockDecomposition
