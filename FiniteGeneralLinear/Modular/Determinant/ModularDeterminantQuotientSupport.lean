module

public import FiniteGeneralLinear.Modular.Determinant.ModularDeterminantBlockSupport
public import FiniteGeneralLinear.FiniteGroup.TensorFamilies.TensorFamilyScalarComplement

/-!
# A determinant block and an arbitrary irreducible quotient factor

The zero-form orbit coefficient is an irreducible representation on one
Levi block, twisted by a determinant character on another block. Realize
these as a tensor family using actual isomorphism-class representatives,
and apply the proved determinant-block support comparison. Other blocks
act trivially, so empty blocks cause no exception.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F k W : Type*} [Field F] [Field k] [AddCommGroup W] [Module k W]
  {n : ℕ} (B : BlockDecomposition n) (i j : Fin B.length)
  (α : Fˣ →* kˣ) (τ : Representation k (GeneralLinear (B.size j) F) W)

/-- The quotient factor on `j`, twisted by the determinant character on
the distinct block `i`. All other block actions are trivial. -/
def determinantBlockQuotient : Representation k (B.Levi (F := F)) W :=
  characterTwist (τ.comp (Pi.evalMonoidHom _ j))
    ((determinantCharacter α (B.size i)).comp (Pi.evalMonoidHom _ i))

/-- The determinant character in its specified block and the trivial
characters in all other positions. -/
def determinantBlockCharacters : ∀ l : Fin B.length, Character k (GeneralLinear (B.size l) F) :=
  Pi.mulSingle i (determinantCharacter α (B.size i))

variable [Module.Finite k W] [Representation.IsIrreducible τ]

/-- The tensor family of the quotient factor and character factors is
the actual determinant-twisted quotient representation. -/
def determinantBlockQuotientFamilyEquiv (hij : i ≠ j) :
    (externalTensorFamily (fun l => (scalarComplementClass
      (G := fun l => GeneralLinear (B.size l) F) j τ
      (determinantBlockCharacters B i α) l).representation)).Equiv
        (determinantBlockQuotient B i j α τ) := by
  classical
  let χ := determinantBlockCharacters B i α
  let e := scalarComplementClassesEquiv (G := fun l => GeneralLinear (B.size l) F) j τ χ
  have hp (g : B.Levi (F := F)) :
      (∏ l : ({j}ᶜ : Set (Fin B.length)), χ l (g l)) =
        determinantCharacter α (B.size i) (g i) := by
    let l₀ : ({j}ᶜ : Set (Fin B.length)) := ⟨i, hij⟩
    rw [Finset.prod_eq_single l₀]
    · simp [χ, determinantBlockCharacters, l₀]
    · intro l _ hl
      have hli : (l : Fin B.length) ≠ i := fun he => hl (Subtype.ext he)
      simp [χ, determinantBlockCharacters, hli]
    · simp
  have he :
      ((characterTwist (τ.comp (MonoidHom.snd _ _))
        ((piCharacter (fun l : ({j}ᶜ : Set (Fin B.length)) => χ l)).comp
          (MonoidHom.fst _ _))).comp (piTailHeadGroup (G := fun l =>
            GeneralLinear (B.size l) F) j).toMonoidHom) =
      determinantBlockQuotient B i j α τ := by
    apply MonoidHom.ext
    intro g
    apply LinearMap.ext
    intro x
    change ((∏ l : ({j}ᶜ : Set (Fin B.length)), χ l (g l) : kˣ) : k) • τ (g j) x =
      (determinantCharacter α (B.size i) (g i) : k) • τ (g j) x
    rw [hp]
  rw [he] at e
  exact e

variable [Finite F] [IsAlgClosed k] {X : Type*} [AddCommGroup X] [Module k X]

/-- A forbidden positive determinant block kills every map from a
representation embedded in the specified original cuspidal induction. -/
theorem ModularCuspidalData.determinant_quotient_induction_hom_eq_zero
    (D : ModularCuspidalData F k n) (hq : (Nat.card F : k) ≠ 0)
    (hij : i ≠ j) (hi : 0 < B.size i)
    (hα : modularRankOneCharacterClass α ∉ D.classes)
    (π : Representation k (GeneralLinear n F) X) (hπ : D.Embeds π)
    (T : π.IntertwiningMap (B.induction (determinantBlockQuotient B i j α τ))) : T = 0 := by
  classical
  let χ := determinantBlockCharacters B i α
  let C := scalarComplementClass (G := fun l => GeneralLinear (B.size l) F) j τ χ
  let M : Fin B.length → Type _ := fun l => (C l).representative
  let ρ : ∀ l, Representation k (GeneralLinear (B.size l) F) (M l) :=
    fun l => (C l).representation
  let : ∀ l, Representation.IsIrreducible (ρ l) := fun l =>
    inferInstanceAs (Representation.IsIrreducible (C l).representation)
  let ei : (ρ i).Equiv (characterRepresentation (determinantCharacter α (B.size i))) := by
    have e := scalarComplementClass_other (G := fun l => GeneralLinear (B.size l) F) j τ χ i hij
    have hχ : χ i = determinantCharacter α (B.size i) := by simp [χ, determinantBlockCharacters]
    rw [hχ] at e
    exact e
  let e := determinantBlockQuotientFamilyEquiv B i j α τ hij
  let eI := coindEquiv B.parabolic.subtype (representationCompEquiv B.projection e.symm)
  have hz := D.determinant_block_induction_hom_eq_zero B ρ hq i hi α hα ei π hπ
    (eI.toIntertwiningMap.comp T)
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  apply eI.toLinearEquiv.injective
  change eI (T x) = eI 0
  rw [map_zero]
  exact DFunLike.congr_fun hz x

end FiniteGeneralLinear
