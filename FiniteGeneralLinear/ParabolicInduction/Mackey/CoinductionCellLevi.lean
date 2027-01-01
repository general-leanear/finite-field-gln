module

public import FiniteGeneralLinear.Modular.Jacquet.ModularMatchingCells
public import FiniteGeneralLinear.ParabolicInduction.Mackey.UnsplitCellActions
public import FiniteGeneralLinear.FiniteGroup.Mackey.CoinductionMackeyJacquetInduction

/-!
# The actual Levi image of a general-linear Mackey cell

The canonical Bruhat intersection is isomorphic to the right stabilizer
used by coinduction. Its image in the column Levi is exactly the product
of the column parabolics, by the existing column quotient and its section.
These identifications retain the original row action and the actual
coinduction source map; they do not assume that the coefficient
characteristic is zero or that the table is a matching.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.ParameterMatrix

variable {F : Type*} [Field F] {n : ℕ} {μ ν : Composition n}
  (A : ParameterMatrix μ ν)

/-- The canonical intersection and the actual right stabilizer of its
Bruhat representative describe the same subgroup in the two coordinates. -/
def coindStabilizerEquiv : A.intersection (F := F) ≃*
    coindOrbitRightStabilizer (parabolic (F := F) μ).subtype (parabolic ν) A.representative :=
  MulEquiv.ofBijective A.toCoindStabilizer (by
    constructor
    · intro g h he
      apply Subtype.ext
      have hv := congrArg (fun s => s.val.val) he
      change A.representative⁻¹ * g.val * A.representative =
        A.representative⁻¹ * h.val * A.representative at hv
      exact mul_left_cancel (mul_right_cancel hv)
    · intro s
      let p := coindOrbitStabilizerToSource (parabolic (F := F) μ).subtype
        Subtype.val_injective (parabolic ν) A.representative s
      have hp : p.val = A.representative * s.val.val * A.representative⁻¹ :=
        coindOrbitStabilizerToSource_apply (parabolic (F := F) μ).subtype
          Subtype.val_injective (parabolic ν) A.representative s
      have hc : A.representative⁻¹ * p.val * A.representative = s.val.val := by
        rw [hp]
        group
      let g : A.intersection (F := F) := ⟨p.val, ⟨p.property, by
        change A.representative⁻¹ * p.val * A.representative ∈ parabolic ν
        rw [hc]
        exact s.val.property⟩⟩
      refine ⟨g, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      exact hc)

/-- Transport back to the source of the actual Mackey cell recovers the
row inclusion of the canonical intersection. -/
theorem coindStabilizerEquiv_source
    (s : coindOrbitRightStabilizer (parabolic (F := F) μ).subtype (parabolic ν) A.representative) :
    coindOrbitStabilizerToSource (parabolic (F := F) μ).subtype Subtype.val_injective
        (parabolic ν) A.representative s = A.rowInclusion (A.coindStabilizerEquiv.symm s) := by
  have h := A.toCoindStabilizer_source (A.coindStabilizerEquiv.symm s)
  have he : A.toCoindStabilizer (A.coindStabilizerEquiv.symm s) = s :=
    A.coindStabilizerEquiv.apply_symm_apply s
  rw [he] at h
  exact h

/-- The actual Levi projection of a cell stabilizer is the original
column Levi map in canonical intersection coordinates. -/
theorem coindStabilizerEquiv_levi
    (s : coindOrbitRightStabilizer (parabolic (F := F) μ).subtype (parabolic ν) A.representative) :
    leviProjection ν s.val = A.columnLevi (A.coindStabilizerEquiv.symm s) := by
  have he : A.toCoindStabilizer (A.coindStabilizerEquiv.symm s) = s :=
    A.coindStabilizerEquiv.apply_symm_apply s
  exact (congrArg (fun t => leviProjection ν t.val) he).symm

/-- The actual cell Levi image is the product of the proved column
parabolics, including columns with empty internal blocks. -/
theorem coindOrbitLeviImage_eq_columnParabolics :
    coindOrbitLeviImage (parabolic (F := F) μ).subtype (parabolic ν)
        (leviProjection ν) A.representative =
      Subgroup.pi Set.univ (fun j => (A.columnDecomposition j).parabolic (F := F)) := by
  ext l
  constructor
  · rintro ⟨s, hs, rfl⟩
    change ∀ j, j ∈ Set.univ → leviProjection ν s j ∈ (A.columnDecomposition j).parabolic
    intro j _
    have h := A.coindStabilizerEquiv_levi ⟨s, hs⟩
    rw [h]
    exact A.columnLevi_mem (A.coindStabilizerEquiv.symm ⟨s, hs⟩) j
  · intro hl
    let p : ∀ j, (A.columnDecomposition j).parabolic (F := F) :=
      fun j => ⟨l j, hl j (Set.mem_univ j)⟩
    let s := A.toCoindStabilizer (A.columnProductSection p)
    refine ⟨s.val, s.property, ?_⟩
    funext j
    exact congrArg Subtype.val (congrFun (A.columnQuotient_section p) j)

/-- Parameterize the actual cell Levi image by the product of its
column parabolics, preserving their inclusions in the column Levi. -/
def coindLeviColumnEquiv :
    (∀ j, (A.columnDecomposition j).parabolic (F := F)) ≃*
      coindOrbitLeviImage (parabolic (F := F) μ).subtype (parabolic ν)
        (leviProjection ν) A.representative where
  toFun p := ⟨fun j => (p j).val, by
    rw [A.coindOrbitLeviImage_eq_columnParabolics]
    exact fun j _ => (p j).property⟩
  invFun l j := ⟨l.val j, by
    have h := Eq.mp
      (congrArg (fun H : Subgroup (LeviGroup (F := F) ν) => l.val ∈ H)
        A.coindOrbitLeviImage_eq_columnParabolics) l.property
    exact h j (Set.mem_univ j)⟩
  left_inv p := by funext j; apply Subtype.ext; rfl
  right_inv l := by apply Subtype.ext; rfl
  map_mul' _ _ := rfl

/-- The column-product section gives the prescribed element of the
actual cell Levi image. -/
theorem coindLeviColumnEquiv_section
    (p : ∀ j, (A.columnDecomposition j).parabolic (F := F)) :
    subgroupImageMap (leviProjection ν)
        (coindOrbitRightStabilizer (parabolic (F := F) μ).subtype (parabolic ν) A.representative)
        (A.toCoindStabilizer (A.columnProductSection p)) = A.coindLeviColumnEquiv p := by
  apply Subtype.ext
  funext j
  exact congrArg Subtype.val (congrFun (A.columnQuotient_section p) j)

/-- On an unsplit row table the actual Levi kernel fixes every original
row block. This is the trivial-kernel input for the inducing coefficients. -/
theorem coindStabilizer_kernel_rowLevi_eq_one
    (hA : ∀ i, ∃! j, 0 < A i j)
    (s : coindOrbitRightStabilizer (parabolic (F := F) μ).subtype (parabolic ν) A.representative)
    (hs : leviProjection ν s.val = 1) :
    leviProjection μ (coindOrbitStabilizerToSource (parabolic (F := F) μ).subtype
      Subtype.val_injective (parabolic ν) A.representative s) = 1 := by
  rw [A.coindStabilizerEquiv_source]
  exact A.rowLevi_eq_one_of_unsplit hA (A.coindStabilizerEquiv.symm s)
    ((A.coindStabilizerEquiv_levi s).symm.trans hs)

end FiniteGeneralLinear.ParameterMatrix
