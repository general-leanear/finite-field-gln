module

public import FiniteGeneralLinear.FiniteGroup.TensorFamilies.TensorFamilySplit
public import FiniteGeneralLinear.FiniteGroup.Induction.TensorCharacterInduction
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorEquivalences
public import FiniteGeneralLinear.FiniteGroup.Representations.IrreducibleRepresentationClasses

/-!
# A tensor family with one nonscalar factor

Split off the chosen factor and multiply the character factors on its
complement. The resulting representation is the chosen factor twisted by
their product character. The equivalence uses the actual tensor maps and
requires no semisimplicity or restriction on the coefficient characteristic.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
  {G V : I → Type*} [∀ i, Group (G i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- A tensor family whose other factors are characters is the selected
factor twisted by their product, in the canonical product coordinates. -/
def externalTensorFamilyScalarComplementEquiv {W : Type*} [AddCommGroup W] [Module k W]
    (ρ : ∀ i, Representation k (G i) (V i)) (j : I)
    (χ : ∀ i : ({j}ᶜ : Set I), Character k (G i))
    (e : ∀ i : ({j}ᶜ : Set I), (ρ i).Equiv (characterRepresentation (χ i)))
    (σ : Representation k (G j) W) (ej : (ρ j).Equiv σ) :
    (externalTensorFamily ρ).Equiv
      ((characterTwist (σ.comp (MonoidHom.snd _ _))
        ((piCharacter χ).comp (MonoidHom.fst _ _))).comp
          (piTailHeadGroup (G := G) j).toMonoidHom) :=
  (externalTensorFamilySplitEquiv ρ j).trans
    (representationCompEquiv (piTailHeadGroup (G := G) j).toMonoidHom
      ((externalTensorEquiv
        ((externalTensorFamilyEquiv e).trans (characterTensorFamilyEquiv χ))
        ej).trans (externalTensorCharacterLeftEquiv (piCharacter χ) σ)))

variable {W : Type*} [AddCommGroup W] [Module k W] [Module.Finite k W]

/-- Realize one irreducible factor and the complementary character factors
in the common universe of their isomorphism-class representatives. -/
def scalarComplementClass (j : I) (ρ : Representation k (G j) W)
    [Representation.IsIrreducible ρ] (χ : ∀ i, Character k (G i)) (i : I) :
    IrreducibleRepresentationClass k (G i) := by
  classical
  by_cases h : i = j
  · subst i
    exact IrreducibleRepresentationClass.ofRepresentation ρ
  · exact IrreducibleRepresentationClass.ofRepresentation (characterRepresentation (χ i))

/-- The selected class represents the original irreducible factor. -/
def scalarComplementClass_selected (j : I) (ρ : Representation k (G j) W)
    [Representation.IsIrreducible ρ] (χ : ∀ i, Character k (G i)) :
    (scalarComplementClass j ρ χ j).representation.Equiv ρ := by
  apply Classical.choice
  apply (IrreducibleRepresentationClass.ofRepresentation_eq_iff _ _).mp
  rw [IrreducibleRepresentationClass.ofRepresentation_representation]
  simp [scalarComplementClass]

/-- Every complementary class represents its specified character. -/
def scalarComplementClass_other (j : I) (ρ : Representation k (G j) W)
    [Representation.IsIrreducible ρ] (χ : ∀ i, Character k (G i)) (i : I) (hi : i ≠ j) :
    (scalarComplementClass j ρ χ i).representation.Equiv (characterRepresentation (χ i)) := by
  apply Classical.choice
  apply (IrreducibleRepresentationClass.ofRepresentation_eq_iff _ _).mp
  rw [IrreducibleRepresentationClass.ofRepresentation_representation]
  simp only [scalarComplementClass, dite_eq_right hi]

/-- The common-universe tensor family recovers the original factor
twisted by the complementary characters. -/
def scalarComplementClassesEquiv (j : I) (ρ : Representation k (G j) W)
    [Representation.IsIrreducible ρ] (χ : ∀ i, Character k (G i)) :
    (externalTensorFamily (fun i => (scalarComplementClass j ρ χ i).representation)).Equiv
      ((characterTwist (ρ.comp (MonoidHom.snd _ _))
        ((piCharacter (fun i : ({j}ᶜ : Set I) => χ i)).comp (MonoidHom.fst _ _))).comp
          (piTailHeadGroup (G := G) j).toMonoidHom) := by
  let C := scalarComplementClass j ρ χ
  let M : I → Type _ := fun i => (C i).representative
  let R : ∀ i, Representation k (G i) (M i) := fun i => (C i).representation
  let ec (i : ({j}ᶜ : Set I)) :
      (R i).Equiv (characterRepresentation (χ i)) :=
    scalarComplementClass_other j ρ χ i i.property
  exact externalTensorFamilyScalarComplementEquiv (k := k) (G := G) (V := M) R j
    (fun i : ({j}ᶜ : Set I) => χ i) ec ρ (scalarComplementClass_selected j ρ χ)

end FiniteGeneralLinear
