module

public import FiniteGeneralLinear.ParabolicInduction.Support.DisjointSupportIrreducible
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorConstituents
public import FiniteGeneralLinear.FiniteGroup.Constituents.IrreducibleEmbeddings

/-!
# Selecting irreducible parabolic factors

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.BlockDecomposition

variable {F k : Type*} [Field F] [Finite F] [Field k] [CharZero k] [IsAlgClosed k]
  {n : ℕ} (D : BlockDecomposition n) {V : Fin D.length → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, Module.Finite k (V i)]
  {W : Type*} [AddCommGroup W] [Module k W] [Module.Finite k W]

/-- Select irreducible inducing constituents without losing the chosen ambient constituent. -/
theorem exists_irreducible_inducing_constituents
    (π : ∀ i, Representation k (GeneralLinear (D.size i) F) (V i))
    (ρ : Representation k (GeneralLinear n F) W) [Representation.IsIrreducible ρ]
    (hρ : IsSubrepresentation ρ (D.induction (externalTensorFamily π))) :
    ∃ χ : ∀ i, IrreducibleCharacter k (GeneralLinear (D.size i) F),
      IsSubrepresentation ρ (D.induction (externalTensorFamily (fun i => (χ i).representation))) ∧
      ∀ i, IsSubrepresentation (χ i).representation (π i) := by
  let := irreducible_nontrivial ρ
  have hh := hρ.finrank_ne_zero
  rw [(D.adjunction ρ (externalTensorFamily π)).finrank_eq] at hh
  obtain ⟨χ, hχ, hi⟩ := exists_tensor_irreducibles_of_intertwining_ne_zero (D.jacquet ρ) π hh
  refine ⟨χ, isSubrepresentation_of_finrank_ne_zero ?_, hi⟩
  rwa [(D.adjunction ρ (externalTensorFamily (fun i => (χ i).representation))).finrank_eq]

/-- Disjoint supports imply irreducibility for decompositions with arbitrary coordinates. -/
theorem induction_irreducible_of_disjoint_supports
    (π : ∀ i, Representation k (GeneralLinear (D.size i) F) (V i))
    [∀ i, Representation.IsIrreducible (π i)]
    (hdis : Pairwise (fun i j => Disjoint (cuspidalSupport (π i)) (cuspidalSupport (π j)))) :
    Representation.IsIrreducible (D.induction (externalTensorFamily π)) := by
  let N := D.normalization
  have hi (i) : Representation.IsIrreducible (N.factors π i) :=
    (irreducible_comp_groupEquiv_iff (generalLinearCongr (N.size_eq i)) (π (N.label i))).mp
      inferInstance
  apply (irreducible_equiv_iff (N.productInductionEquiv π)).mpr
  apply parabolicProduct_irreducible_of_disjoint_supports
  intro i j hij
  have hs (i) : cuspidalSupport (N.factors π i) = cuspidalSupport (π (N.label i)) := by
    let : Representation.IsIrreducible ((π (N.label i)).comp
        (generalLinearCongr (N.size_eq i)).toMonoidHom) := hi i
    exact cuspidalSupport_degree_transport (N.size_eq i) (π (N.label i))
  rw [hs, hs]
  exact hdis (fun h => hij (N.label.injective h))

end FiniteGeneralLinear.BlockDecomposition
