module

public import FiniteGeneralLinear.Modular.CuspidalData.ModularCuspidalData
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorEquivalences

/-!
# Cuspidal data from an actual family of representations

A positive composition and finite-dimensional irreducible cuspidal
representations on its blocks define modular cuspidal data. Replacing
each actual factor by the chosen representative of its isomorphism class
gives an equivalence of the parabolic inductions. This interface retains
the actual coefficient representations and uses no semisimplicity.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.ModularCuspidalData

variable {F k : Type*} [Field F] [Field k] {n : ℕ} (μ : Composition n)
  {V : Fin μ.length → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, Module.Finite k (V i)]
  (ρ : ∀ i, Representation k (GeneralLinear (μ.blocksFun i) F) (V i))
  [∀ i, Representation.IsIrreducible (ρ i)] (hρ : ∀ i, IsCuspidal (ρ i))

/-- Package an actual cuspidal family on a positive composition as
modular cuspidal inducing data. -/
def ofFamily : ModularCuspidalData F k n where
  blocks := BlockDecomposition.ofComposition μ
  positive i := μ.one_le_blocksFun i
  factors i := IrreducibleRepresentationClass.ofRepresentation (ρ i)
  cuspidal i := by
    let c := IrreducibleRepresentationClass.ofRepresentation (ρ i)
    obtain ⟨e⟩ := (IrreducibleRepresentationClass.ofRepresentation_eq_iff (ρ i) c.representation).mp
      (IrreducibleRepresentationClass.ofRepresentation_representation c).symm
    exact (hρ i).of_equiv e

/-- An actual cuspidal factor agrees with the chosen representative in
the data obtained from that family. -/
def ofFamilyFactorEquiv (i : Fin μ.length) :
    (ρ i).Equiv ((ofFamily μ ρ hρ).factor i) :=
  ((IrreducibleRepresentationClass.ofRepresentation_eq_iff (ρ i)
    (IrreducibleRepresentationClass.ofRepresentation (ρ i)).representation).mp
      (IrreducibleRepresentationClass.ofRepresentation_representation
        (IrreducibleRepresentationClass.ofRepresentation (ρ i))).symm).some

/-- Passing from an actual cuspidal family to its isomorphism classes
preserves the induced representation in every coefficient characteristic. -/
def ofFamilyInducedEquiv :
    (parabolicProduct μ ρ).Equiv (ofFamily μ ρ hρ).induced :=
  coindEquiv (parabolic μ).subtype
    (representationCompEquiv (leviProjection μ)
      (externalTensorFamilyEquiv (ofFamilyFactorEquiv μ ρ hρ)))

end FiniteGeneralLinear.ModularCuspidalData
