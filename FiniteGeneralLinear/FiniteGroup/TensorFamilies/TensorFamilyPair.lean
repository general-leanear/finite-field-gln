module

public import FiniteGeneralLinear.FiniteGroup.TensorFamilies.TensorFamilyScalarComplement

/-!
# Two distinguished factors of an external tensor family

When all other factors are trivial character lines, the external tensor
family is the binary tensor product of its two distinguished factors.
Splitting the family twice reuses the existing tensor equivalences. No
semisimplicity or restriction on coefficient characteristic is required.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
  {G V : I → Type*} [∀ i, Group (G i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- Removing trivial character lines leaves the selected factor, pulled
back along evaluation at its index. -/
def externalTensorFamilyTrivialComplementEquiv {W : Type*}
    [AddCommGroup W] [Module k W]
    (ρ : ∀ i, Representation k (G i) (V i)) (j : I)
    (σ : Representation k (G j) W) (ej : (ρ j).Equiv σ)
    (e : ∀ i : ({j}ᶜ : Set I), (ρ i).Equiv (characterRepresentation 1)) :
    (externalTensorFamily ρ).Equiv (σ.comp (Pi.evalMonoidHom G j)) := by
  let u := externalTensorFamilyScalarComplementEquiv ρ j (fun _ => 1) e σ ej
  have h : ((characterTwist (σ.comp (MonoidHom.snd _ _))
      ((piCharacter (fun i : ({j}ᶜ : Set I) => (1 : Character k (G i)))).comp
        (MonoidHom.fst _ _))).comp (piTailHeadGroup (G := G) j).toMonoidHom) =
      σ.comp (Pi.evalMonoidHom G j) := by
    ext g x
    simp only [MonoidHom.comp_apply, characterTwist_apply, piCharacter,
      MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.one_apply, Finset.prod_const_one,
      Units.val_one, one_smul]
    rfl
  rw [h] at u
  exact u

/-- A family with two distinguished factors and trivial character lines
elsewhere is their binary tensor product, with the original factor actions. -/
def externalTensorFamilyPairEquiv {W Z : Type*}
    [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z]
    (ρ : ∀ i, Representation k (G i) (V i)) (i j : I) (hij : i ≠ j)
    (σ : Representation k (G i) W) (τ : Representation k (G j) Z)
    (ei : (ρ i).Equiv σ) (ej : (ρ j).Equiv τ)
    (e : ∀ l, l ≠ i → l ≠ j → (ρ l).Equiv (characterRepresentation 1)) :
    (externalTensorFamily ρ).Equiv
      ((externalTensor σ τ).comp ((Pi.evalMonoidHom G i).prod (Pi.evalMonoidHom G j))) := by
  let i' : ({j}ᶜ : Set I) := ⟨i, hij⟩
  let u := externalTensorFamilyTrivialComplementEquiv
    (fun l : ({j}ᶜ : Set I) => ρ l) i' σ ei (fun l =>
      e l.val.val (fun h => l.property (Subtype.ext h)) l.val.property)
  exact (externalTensorFamilySplitEquiv ρ j).trans
    (representationCompEquiv (piTailHeadGroup (G := G) j).toMonoidHom
      (externalTensorEquiv u ej))

variable {W Z : Type*} [AddCommGroup W] [Module k W] [Module.Finite k W]
  [AddCommGroup Z] [Module k Z] [Module.Finite k Z]

/-- Put two irreducibles and trivial complementary lines in the common
universe of isomorphism-class representatives. -/
def pairClass (i j : I) (σ : Representation k (G i) W) (τ : Representation k (G j) Z)
    [Representation.IsIrreducible σ] [Representation.IsIrreducible τ] (l : I) :
    IrreducibleRepresentationClass k (G l) := by
  classical
  by_cases h : l = j
  · subst l
    exact IrreducibleRepresentationClass.ofRepresentation τ
  · exact scalarComplementClass i σ (fun _ => 1) l

/-- The first distinguished class represents the first original factor. -/
def pairClass_first (i j : I) (hij : i ≠ j)
    (σ : Representation k (G i) W) (τ : Representation k (G j) Z)
    [Representation.IsIrreducible σ] [Representation.IsIrreducible τ] :
    (pairClass i j σ τ i).representation.Equiv σ := by
  apply Classical.choice
  apply (IrreducibleRepresentationClass.ofRepresentation_eq_iff _ _).mp
  rw [IrreducibleRepresentationClass.ofRepresentation_representation]
  simp [pairClass, scalarComplementClass, hij]

/-- The second distinguished class represents the second original factor. -/
def pairClass_second (i j : I)
    (σ : Representation k (G i) W) (τ : Representation k (G j) Z)
    [Representation.IsIrreducible σ] [Representation.IsIrreducible τ] :
    (pairClass i j σ τ j).representation.Equiv τ := by
  apply Classical.choice
  apply (IrreducibleRepresentationClass.ofRepresentation_eq_iff _ _).mp
  rw [IrreducibleRepresentationClass.ofRepresentation_representation]
  simp [pairClass]

/-- Every other class is the trivial character line. -/
def pairClass_other (i j : I)
    (σ : Representation k (G i) W) (τ : Representation k (G j) Z)
    [Representation.IsIrreducible σ] [Representation.IsIrreducible τ]
    (l : I) (hli : l ≠ i) (hlj : l ≠ j) :
    (pairClass i j σ τ l).representation.Equiv (characterRepresentation 1) := by
  apply Classical.choice
  apply (IrreducibleRepresentationClass.ofRepresentation_eq_iff _ _).mp
  rw [IrreducibleRepresentationClass.ofRepresentation_representation]
  simp only [pairClass, dite_eq_right hlj, scalarComplementClass, dite_eq_right hli]

/-- The class representatives recover the actual binary external tensor,
with no change to either group action. -/
def pairClassesEquiv (i j : I) (hij : i ≠ j)
    (σ : Representation k (G i) W) (τ : Representation k (G j) Z)
    [Representation.IsIrreducible σ] [Representation.IsIrreducible τ] :
    (externalTensorFamily (fun l => (pairClass i j σ τ l).representation)).Equiv
      ((externalTensor σ τ).comp ((Pi.evalMonoidHom G i).prod (Pi.evalMonoidHom G j))) := by
  let C := pairClass i j σ τ
  let M : I → Type _ := fun l => (C l).representative
  let R : ∀ l, Representation k (G l) (M l) := fun l => (C l).representation
  exact externalTensorFamilyPairEquiv (G := G) (V := M) R i j hij σ τ
    (pairClass_first i j hij σ τ) (pairClass_second i j σ τ)
    (pairClass_other i j σ τ)

end FiniteGeneralLinear
