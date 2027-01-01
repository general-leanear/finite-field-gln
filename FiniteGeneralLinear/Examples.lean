module

public import FiniteGeneralLinear.Core
public import FiniteGeneralLinear.FiniteGroup
public import FiniteGeneralLinear.ParabolicInduction
public import FiniteGeneralLinear.Whittaker

/-!
# Examples and convention checks

The first examples check the numerical compositions and the direction of `w_A`
in the source. The remaining sections demonstrate the public representation APIs:
averaging onto fixed vectors, character projections, induced-function covariance,
rank-one cuspidality, and realization of generic irreducibles in Whittaker models.

The repository check `scripts/check.sh` compiles these examples.
The numerical examples use kernel-checked proofs (`decide`, not `native_decide`).
-/

@[expose] public section

namespace FiniteGeneralLinear.Examples

open scoped BigOperators

/-- The composition `[5, 2, 1, 3]` used to illustrate partition conjugation. -/
def composition5213 : Composition 11 := ⟨[5, 2, 1, 3], by decide, rfl⟩

/-- The example in Definition 2.10. -/
example : (conjugate composition5213).blocks = [4, 3, 2, 1, 1] := by
  rw [conjugate_blocks]
  rw [YoungDiagram.rowLens, YoungDiagram.colLen_transpose, YoungDiagram.rowLen_eq_card]
  rw [show (YoungDiagram.ofPartition (partitionOf composition5213)).transpose.rowLen =
    (fun i => ((YoungDiagram.ofPartition (partitionOf composition5213)).col i).card) from
    funext (fun i => by rw [YoungDiagram.rowLen_transpose, YoungDiagram.colLen_eq_card])]
  simp only [YoungDiagram.ofPartition, partitionOf, composition5213, Multiset.coe_sort,
    List.mergeSort_eq_insertionSort]
  norm_num [YoungDiagram.ofRowLens, YoungDiagram.row, YoungDiagram.col,
    YoungDiagram.cellsOfRowLens, Finset.range_add_one]
  decide +kernel

/-- The partition `[3, 1, 1, 1]` in the incomparable-partition example. -/
def partition3111 : Composition 6 := ⟨[3, 1, 1, 1], by decide, rfl⟩
/-- The partition `[2, 2, 2]` in the incomparable-partition example. -/
def partition222 : Composition 6 := ⟨[2, 2, 2], by decide, rfl⟩

/-- The incomparable partitions following Definition 2.11. -/
example : ¬ Dominates partition3111 partition222 := by
  intro h
  have he := h 3
  rw [sorted_eq (by decide : IsPartition partition3111),
    sorted_eq (by decide : IsPartition partition222)] at he
  norm_num [partition3111, partition222] at he

example : ¬ Dominates partition222 partition3111 := by
  intro h
  have he := h 1
  rw [sorted_eq (by decide : IsPartition partition3111),
    sorted_eq (by decide : IsPartition partition222)] at he
  norm_num [partition3111, partition222] at he

/-- The row margins `[4, 4, 4]` of the printed parameter matrix. -/
abbrev rows444 : Composition 12 := ⟨[4, 4, 4], by decide, rfl⟩
/-- The column margins `[4, 2, 6]` of the printed parameter matrix. -/
abbrev columns426 : Composition 12 := ⟨[4, 2, 6], by decide, rfl⟩

/-- The parameter matrix on page 22. -/
abbrev page22Matrix : ParameterMatrix rows444 columns426 where
  entries := ![![2, 1, 1], ![1, 0, 3], ![1, 1, 2]]
  row_sum := by decide
  col_sum := by decide

private def page22Cells : Fin 12 → page22Matrix.Cell :=
  ![⟨0, 0, ⟨0, by decide⟩⟩, ⟨0, 0, ⟨1, by decide⟩⟩,
    ⟨1, 0, ⟨0, by decide⟩⟩, ⟨2, 0, ⟨0, by decide⟩⟩,
    ⟨0, 1, ⟨0, by decide⟩⟩, ⟨2, 1, ⟨0, by decide⟩⟩,
    ⟨0, 2, ⟨0, by decide⟩⟩, ⟨1, 2, ⟨0, by decide⟩⟩,
    ⟨1, 2, ⟨1, by decide⟩⟩, ⟨1, 2, ⟨2, by decide⟩⟩,
    ⟨2, 2, ⟨0, by decide⟩⟩, ⟨2, 2, ⟨1, by decide⟩⟩]

/-- Columns of the permutation matrix printed on page 22, numbered from zero. -/
example : ∀ i : Fin 12, page22Matrix.permutation i =
    (![0, 1, 4, 8, 2, 9, 3, 5, 6, 7, 10, 11] : Fin 12 → Fin 12) i := by
  have hc (i : Fin 12) : page22Matrix.columnEquiv (page22Cells i) = i := by
    apply Fin.ext
    fin_cases i <;>
      simp only [page22Cells, Matrix.cons_val_zero] <;> decide
  intro i
  rw [← hc i, ParameterMatrix.permutation_columnEquiv, hc]
  apply Fin.ext
  fin_cases i <;>
    simp only [page22Cells, Matrix.cons_val_zero] <;> decide

example : parameterOfPermutation rows444 columns426 page22Matrix.permutation = page22Matrix :=
  page22Matrix.parameterOfPermutation_permutation

/-- The equality case of Theorem 3.8 has exactly one zero-one matrix. -/
example : Fintype.card {A : ParameterMatrix partition3111 (conjugate partition3111) //
    A.IsZeroOne} = 1 :=
  ParameterMatrix.card_zeroOne_conjugate (by decide)

/-- Empty compositions and zero-sized matrices are supported. -/
example : Subsingleton (ParameterMatrix (Composition.ones 0) (Composition.ones 0)) := by
  constructor
  intro A B
  ext i
  exact Fin.elim0 i

/-- The zero-one margin inequality rules out impossible margins. -/
example (A : ParameterMatrix (⟨[3, 1], by decide, rfl⟩ : Composition 4)
    (⟨[2, 2], by decide, rfl⟩ : Composition 4)) : ¬ A.IsZeroOne := by
  intro h
  have he := h.rows_sum_le ({0} : Finset (Fin 2))
  change 3 ≤ ∑ j : Fin 2, min (![2, 2] j) 1 at he
  norm_num [Fin.sum_univ_two] at he

section FiniteGroup

variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]

/-- Averaging a vector twice gives the same result as averaging it once. -/
example (ρ : Representation ℂ G V) (v : V) :
    averagingProjection ρ (averagingProjection ρ v) = averagingProjection ρ v :=
  averagingProjection_of_invariant ρ (averagingProjection_mem ρ v)

/-- Character-weighted averaging produces a vector in the requested character eigenspace. -/
example (ρ : Representation ℂ G V) (χ : Character ℂ G) (v : V) :
    characterProjection ρ χ v ∈ characterSpace ρ χ :=
  characterProjection_mem ρ χ v

/-- An induced function transforms on the left by the inducing representation;
the ambient representation itself acts by right translation. -/
example (H : Subgroup G) (τ : Representation ℂ H V) (f : InducedSpace H τ)
    (h : H) (g : G) : f.val (h * g) = τ h (f.val g) :=
  (mem_inducedSpace H τ f.val).mp f.property h g

end FiniteGroup

section GeneralLinear

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module ℂ V]
  [Module.Finite ℂ V] {n : ℕ}

/-- A multiplicative field character gives a cuspidal representation of `GL₁`. -/
example (α : Fˣ →* ℂˣ) : IsCuspidal (rankOneRepresentation α) :=
  isCuspidal_degree_one _

/-- A generic irreducible has a one-dimensional Whittaker vector space. -/
example (π : Representation ℂ (GeneralLinear n F) V) [Representation.IsIrreducible π]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) (hπ : Whittaker.IsGeneric π ψ) :
    Module.finrank ℂ (Whittaker.vectors π ψ) = 1 :=
  Whittaker.irreducible_generic_whittakerType π ψ hψ hπ

/-- Choose a nonzero Whittaker functional and obtain an actual representation equivalence
between an irreducible generic representation and its induced-function model. -/
example (π : Representation ℂ (GeneralLinear n F) V) [Representation.IsIrreducible π]
    (ψ : AddChar F ℂ) (hπ : Whittaker.IsGeneric π ψ) :
    ∃ ℓ : Whittaker.functionals π ψ, ℓ ≠ 0 ∧
      Nonempty (π.Equiv (Whittaker.model π ψ ℓ).toRepresentation) := by
  obtain ⟨ℓ, hℓ⟩ := (Whittaker.isGeneric_iff_functional π ψ).mp hπ
  exact ⟨ℓ, hℓ, ⟨Whittaker.modelEquiv π ψ ℓ hℓ⟩⟩

end GeneralLinear

section GenericClassification

variable {F : Type*} [Field F] [Finite F] {n : ℕ}

/-- The generic classification can be used to identify two irreducibles from
their common cuspidal data, without choosing an isomorphism of representations. -/
example (D : CuspidalData F ℂ n) (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (χ η : IrreducibleCharacter ℂ (GeneralLinear n F))
    (hχ : Whittaker.IsGeneric χ.representation ψ)
    (hη : Whittaker.IsGeneric η.representation ψ)
    (hχD : cuspidalSupport χ.representation = D.classes)
    (hηD : cuspidalSupport η.representation = D.classes) : χ = η := by
  obtain ⟨_, _, unique⟩ := Whittaker.existsUnique_generic_of_cuspidalSupport D ψ hψ
  exact (unique χ ⟨hχ, hχD⟩).trans (unique η ⟨hη, hηD⟩).symm

end GenericClassification

end FiniteGeneralLinear.Examples
