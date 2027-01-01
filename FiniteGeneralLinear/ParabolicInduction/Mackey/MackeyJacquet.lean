module

public import FiniteGeneralLinear.FiniteGroup.Constituents.CommonJacquet
public import FiniteGeneralLinear.ParabolicInduction.Mackey.IntersectionRetractions

/-!
# Mackey decomposition through the common cell Levi

Each parabolic Mackey summand reduces to an intertwining space between Jacquet
representations of the product of the cell groups. The reduction uses the
proved kernel factorization, not an assumption on common irreducible factors.
This is the geometric representation-theoretic step of Theorem 3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped BigOperators

variable {F k V W : Type*} [Field F] [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {n : ℕ} {μ ν : Composition n}

namespace ParameterMatrix

/-- The column inducing representation, restricted to the common cell Levi by Jacquet. -/
abbrev columnCellJacquet (A : ParameterMatrix μ ν)
    (ρ : Representation k (LeviGroup (F := F) ν) V) :=
  splitJacquet A.cellProjection A.cellSection (ρ.comp A.columnLevi)

/-- The row inducing representation, restricted to the common cell Levi by Jacquet. -/
abbrev rowCellJacquet (A : ParameterMatrix μ ν)
    (τ : Representation k (LeviGroup (F := F) μ) W) :=
  splitJacquet A.cellProjection A.cellSection (τ.comp A.rowLevi)

/-- Replace stabilizer-pair coordinates by the actual intersection subgroup. -/
def mackeyIntersectionEquiv (A : ParameterMatrix μ ν)
    (ρ : Representation k (LeviGroup (F := F) ν) V)
    (τ : Representation k (LeviGroup (F := F) μ) W) :
    MackeyFiber (inflate ν ρ) (inflate μ τ) A.representative ≃ₗ[k]
      Representation.IntertwiningMap (ρ.comp A.columnLevi) (τ.comp A.rowLevi) :=
  intertwiningGroupEquiv
    (stabilizerIntersectionEquiv (parabolic ν) (parabolic μ) A.representative).symm
    (stabilizerSource (inflate ν ρ) A.representative)
    (stabilizerTarget (inflate μ τ) A.representative)

/-- The common diagonal-cell quotient suffices for each Mackey summand. -/
def mackeyCellEquiv [Finite F] [CharZero k] (A : ParameterMatrix μ ν)
    (ρ : Representation k (LeviGroup (F := F) ν) V)
    (τ : Representation k (LeviGroup (F := F) μ) W) :
    MackeyFiber (inflate ν ρ) (inflate μ τ) A.representative ≃ₗ[k]
      Representation.IntertwiningMap (A.columnCellJacquet ρ) (A.rowCellJacquet τ) := by
  let := Fintype.ofFinite (A.cellProjection (F := F)).ker
  refine (A.mackeyIntersectionEquiv ρ τ).trans
    (commonJacquetHomEquiv A.cellProjection A.cellSection A.cellProjection_section
      (ρ.comp A.columnLevi) (τ.comp A.rowLevi) ?_)
  intro u
  obtain ⟨a, b, he, ha, hb⟩ := A.cellKernel_factorization u
  refine ⟨a, b, he, ?_, ?_⟩
  · change ρ (A.columnLevi a) = 1
    rw [ha, map_one]
  · change τ (A.rowLevi b) = 1
    rw [hb, map_one]

end ParameterMatrix

/-- Parabolic Mackey theory expressed entirely in terms of the common cell Levis. -/
def parabolicMackeyJacquet [Finite F] [CharZero k] (μ ν : Composition n)
    (ρ : Representation k (LeviGroup (F := F) ν) V)
    (τ : Representation k (LeviGroup (F := F) μ) W) :
    (parabolicInduction ν ρ).IntertwiningMap (parabolicInduction μ τ) ≃ₗ[k]
      (∀ A : ParameterMatrix μ ν,
        Representation.IntertwiningMap (A.columnCellJacquet ρ) (A.rowCellJacquet τ)) :=
  (parabolicMackey μ ν ρ τ).trans (LinearEquiv.piCongrRight fun A => A.mackeyCellEquiv ρ τ)

/-- The dimension formula before decomposing the cell-Levi representations into irreducibles.

Reference: Carmon2023, Theorems 3.15 and 3.18 (tabular multiplicity
and cuspidal intertwiners);
Math738Lectures, Chapter 4, sections on parabolic induction and cuspidal representations.
-/
theorem finrank_parabolic_intertwining_jacquet [Finite F] [CharZero k]
    [Module.Finite k V] [Module.Finite k W] (μ ν : Composition n)
    (ρ : Representation k (LeviGroup (F := F) ν) V)
    (τ : Representation k (LeviGroup (F := F) μ) W) :
    Module.finrank k ((parabolicInduction ν ρ).IntertwiningMap (parabolicInduction μ τ)) =
      ∑ A : ParameterMatrix μ ν,
        Module.finrank k (Representation.IntertwiningMap
          (A.columnCellJacquet ρ) (A.rowCellJacquet τ)) := by
  rw [(parabolicMackeyJacquet μ ν ρ τ).finrank_eq, Module.finrank_pi_fintype]

end FiniteGeneralLinear
