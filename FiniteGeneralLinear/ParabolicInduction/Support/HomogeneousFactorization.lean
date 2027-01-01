module

public import FiniteGeneralLinear.ParabolicInduction.Support.HomogeneousGrouping
public import FiniteGeneralLinear.ParabolicInduction.Products.BlockConstituents

/-!
# Existence of homogeneous factorization

The existence assertion in Corollary 3.26 follows by grouping cuspidal factors,
selecting irreducible constituents in each group, and applying disjoint-support
irreducibility.

## References

- Carmon2023, Theorem 3.18, Proposition 3.22, Definition 3.23 and
Corollaries 3.25–3.27 (cuspidal
  supports and homogeneous factorization); Math738Lectures, Chapter 4, section on cuspidal
  representations.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable (F k : Type*) [Field F] [Finite F] [Field k] [CharZero k] [IsAlgClosed k]

/-- Positive homogeneous irreducible factors, one for each distinct cuspidal class. -/
structure HomogeneousFactorization (n : ℕ) where
  /-- The positive block decomposition supporting the homogeneous irreducible factors. -/
  blocks : BlockDecomposition n
  positive : ∀ i, 0 < blocks.size i
  /-- The irreducible homogeneous character attached to each block. -/
  characters : ∀ i, IrreducibleCharacter k (GeneralLinear (blocks.size i) F)
  /-- The distinct cuspidal class labels indexing the homogeneous factors. -/
  labels : Fin blocks.length → GeneralLinearIrreducible F k
  labels_injective : Function.Injective labels
  homogeneous : ∀ i, IsHomogeneous (labels i) (characters i).representation

variable {F k}

namespace HomogeneousFactorization

variable {n : ℕ} (D : HomogeneousFactorization F k n)

/-- The parabolic product represented by a homogeneous factorization. -/
abbrev Space := InducedSpace D.blocks.parabolic
  ((externalTensorFamily (fun i => (D.characters i).representation)).comp D.blocks.projection)

/-- The induced representation of the homogeneous factors. -/
abbrev induced : Representation k (GeneralLinear n F) D.Space := D.blocks.induction
  (externalTensorFamily (fun i => (D.characters i).representation))

/-- The multiset of homogeneous irreducible factors. -/
def classes : Multiset (GeneralLinearIrreducible F k) :=
  familyMultiset (fun i => ⟨D.blocks.size i, D.characters i⟩)

/-- Distinct homogeneous labels give disjoint supports. -/
theorem disjoint_supports : Pairwise (fun i j =>
    Disjoint (cuspidalSupport (D.characters i).representation)
      (cuspidalSupport (D.characters j).representation)) := by
  intro i j hij
  apply Multiset.disjoint_left.mpr
  intro c hi hj
  exact hij (D.labels_injective ((D.homogeneous i c hi).symm.trans (D.homogeneous j c hj)))

instance isIrreducible_induced : Representation.IsIrreducible (V := D.Space) D.induced :=
  D.blocks.induction_irreducible_of_disjoint_supports _ D.disjoint_supports

end HomogeneousFactorization

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- Every irreducible is a product of positive homogeneous irreducibles with
pairwise disjoint cuspidal supports; degree zero gives the empty product.
-/
theorem exists_homogeneous_factorization (ρ : Representation k (GeneralLinear n F) V)
    [Representation.IsIrreducible ρ] :
    ∃ D : HomogeneousFactorization F k n, Nonempty (ρ.Equiv D.induced) := by
  obtain ⟨C, hC⟩ := exists_cuspidal_inducing_data ρ
  obtain ⟨B, hB, c, hc, E, hE, hclasses⟩ := C.exists_homogeneous_grouping
  let M := InducedSpace (k := k) (V := PiTensorProduct k (fun i => (E i).Space)) B.parabolic
    ((externalTensorFamily (fun i => (E i).induced)).comp B.projection)
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  let : Module k M := M.module
  have hstage : IsSubrepresentation (V := V) (W := M) ρ
      (B.induction (externalTensorFamily (fun i => (E i).induced))) :=
    IsSubrepresentation.trans (U := V) (V := (CuspidalData.refine B E).Space) (W := M)
      (IsSubrepresentation.trans (U := V) (V := C.Space)
        (W := (CuspidalData.refine B E).Space) hC
        (IsSubrepresentation.of_equiv (V := C.Space) (W := (CuspidalData.refine B E).Space)
          (C.equivOfClassesEq _ hclasses.symm)))
      (IsSubrepresentation.of_equiv (V := (CuspidalData.refine B E).Space) (W := M)
        (CuspidalData.refinementEquiv B E).symm)
  obtain ⟨χ, hρ, hχ⟩ := B.exists_irreducible_inducing_constituents
    (V := fun i => (E i).Space) (W := V) (fun i => (E i).induced) ρ hstage
  have hhom (i) : IsHomogeneous (c i) (χ i).representation := by
    intro ξ hξ
    rw [cuspidalSupport_eq (χ i).representation (E i) (hχ i)] at hξ
    exact hE i ξ hξ
  let D : HomogeneousFactorization F k n := ⟨B, hB, χ, c, hc, hhom⟩
  let : Representation.IsIrreducible (V := D.Space)
      (B.induction (externalTensorFamily (fun i => (χ i).representation))) :=
    D.isIrreducible_induced
  exact ⟨D, hρ.nonempty_equiv⟩

end FiniteGeneralLinear
