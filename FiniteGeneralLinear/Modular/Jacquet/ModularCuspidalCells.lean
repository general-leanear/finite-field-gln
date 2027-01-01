module

public import FiniteGeneralLinear.ParabolicInduction.Mackey.RowParabolics
public import FiniteGeneralLinear.ParabolicInduction.Mackey.CuspidalCells
public import FiniteGeneralLinear.FiniteGroup.TensorFamilies.TensorFamilyFixedVectors

/-!
# Cuspidal fixed-vector vanishing on split rows

The product of the row-parabolic unipotent radicals embeds in the column
kernel of a Mackey intersection. A fixed tensor therefore supplies a fixed
vector for each individual row radical. Cuspidality excludes a row with
two nonempty cells, including when some other cells have size zero.

This is the one-sided cuspidal vanishing in the geometric lemma. It works
in arbitrary coefficient characteristic, without irreducibility,
semisimplicity, or finite-dimensionality assumptions.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.ParameterMatrix

variable {F : Type*} [Field F] {n : ℕ} {μ ν : Composition n}

/-- Row-parabolic unipotents, embedded by the existing row section, lie in
the column Levi kernel. -/
theorem rowProductSection_columnLevi_eq_one (A : ParameterMatrix μ ν)
    (p : ∀ i, (A.rowDecomposition i).parabolic (F := F))
    (hp : ∀ i, (A.rowDecomposition i).projection (p i) = 1) :
    A.columnLevi (A.rowProductSection p) = 1 := by
  let g := A.rowProductSection p
  have hrow : A.rowLevi g = fun i => (p i).val := by
    funext i
    exact congrArg Subtype.val (congrFun (A.rowQuotient_section p) i)
  have hr : A.rowRetraction g = g := by
    apply Subtype.ext
    change leviEmbedding μ (A.rowLevi g) = leviEmbedding μ (fun i => (p i).val)
    rw [hrow]
  have hc : A.cellProjection g = 1 := by
    rw [← A.rowQuotient_projection, A.rowQuotient_section]
    exact funext hp
  have he : A.columnRetraction g = 1 := by
    calc
      A.columnRetraction g = A.columnRetraction (A.rowRetraction g) := by rw [hr]
      _ = A.cellSection (A.cellProjection g) := A.column_row_retraction g
      _ = 1 := by rw [hc, map_one]
  have h := congrArg A.columnLevi he
  simpa only [A.columnLevi_columnRetraction, map_one] using h

variable {k : Type*} [Field k] {V : Fin μ.length → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- A nonzero tensor fixed by the column kernel has a nonzero fixed vector
for every individual row-parabolic unipotent radical. -/
theorem exists_row_unipotent_fixed_of_column_kernel_fixed (A : ParameterMatrix μ ν)
    (π : ∀ i, Representation k (GeneralLinear (μ.blocksFun i) F) (V i))
    (v : PiTensorProduct k V) (hv : v ≠ 0)
    (hfix : v ∈ Representation.invariants
      (((externalTensorFamily π).comp A.rowLevi).comp A.columnLevi.ker.subtype))
    (i : Fin μ.length) :
    ∃ x : V i, x ≠ 0 ∧ x ∈ Representation.invariants
      (((π i).comp (A.rowDecomposition i).parabolic.subtype).comp
        (A.rowDecomposition i).projection.ker.subtype) := by
  let π' := fun j => (π j).comp (A.rowDecomposition j).parabolic.subtype
  apply exists_tensorFamily_factor_subgroup_fixed π' i
    (A.rowDecomposition i).projection.ker v hv
  intro u
  let p : ∀ j, (A.rowDecomposition j).parabolic (F := F) := Pi.mulSingle i u.val
  have hp (j : Fin μ.length) : (A.rowDecomposition j).projection (p j) = 1 := by
    by_cases hji : j = i
    · subst j
      simp only [p, Pi.mulSingle_eq_same]
      exact u.property
    · simp [p, hji]
  have hu : A.rowProductSection p ∈ A.columnLevi.ker :=
    A.rowProductSection_columnLevi_eq_one p hp
  have h := hfix ⟨A.rowProductSection p, hu⟩
  change externalTensorFamily π (A.rowLevi (A.rowProductSection p)) v = v at h
  have hrow : A.rowLevi (A.rowProductSection p) = fun j => (p j).val := by
    funext j
    exact congrArg Subtype.val (congrFun (A.rowQuotient_section p) j)
  rw [hrow] at h
  exact h

/-- A split cuspidal row makes the column-kernel fixed space vanish, in
arbitrary coefficient characteristic. -/
theorem column_kernel_invariants_eq_bot_of_split_cuspidal_row (A : ParameterMatrix μ ν)
    (π : ∀ i, Representation k (GeneralLinear (μ.blocksFun i) F) (V i))
    (hπ : ∀ i, IsCuspidal (π i)) (i : Fin μ.length)
    (hi : 1 < (A.rowDecomposition i).active.card) :
    Representation.invariants
      (((externalTensorFamily π).comp A.rowLevi).comp A.columnLevi.ker.subtype) = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro v hv
  by_contra hn
  have hvne : v ≠ 0 := by simpa only [Submodule.mem_bot] using hn
  obtain ⟨x, hx, hxfix⟩ := A.exists_row_unipotent_fixed_of_column_kernel_fixed π v hvne hv i
  rw [(A.rowDecomposition i).invariants_eq_bot_of_isCuspidal (π i) (hπ i) hi] at hxfix
  exact hx hxfix

/-- Nonzero column-kernel fixed vectors force every cuspidal row to be
contained in exactly one cell. -/
theorem unique_row_cell_of_cuspidal_column_kernel_fixed (A : ParameterMatrix μ ν)
    (π : ∀ i, Representation k (GeneralLinear (μ.blocksFun i) F) (V i))
    (hπ : ∀ i, IsCuspidal (π i))
    (v : PiTensorProduct k V) (hv : v ≠ 0)
    (hfix : v ∈ Representation.invariants
      (((externalTensorFamily π).comp A.rowLevi).comp A.columnLevi.ker.subtype)) :
    ∀ i, ∃! j, 0 < A i j := by
  intro i
  have hle : (A.rowDecomposition i).active.card ≤ 1 := by
    by_contra! hi
    have hzero := A.column_kernel_invariants_eq_bot_of_split_cuspidal_row π hπ i hi
    rw [hzero] at hfix
    exact hv hfix
  have hpos := (A.rowDecomposition i).active_card_pos (μ.one_le_blocksFun i)
  have heq : (A.rowDecomposition i).active.card = 1 := by omega
  exact (A.rowDecomposition i).active_card_eq_one_iff.mp heq

end FiniteGeneralLinear.ParameterMatrix
