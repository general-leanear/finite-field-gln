module

public import FiniteGeneralLinear.ParabolicInduction.CuspidalData.CuspidalData
public import FiniteGeneralLinear.ParabolicInduction.Products.SingleBlockInduction
public import Mathlib.Data.List.OfFn

/-! # Ordered irreducible inducing factors

The factor singled out in Carmon's Lemma 5.4 need not be cuspidal.
These data retain the actual ordered coordinate decomposition and
irreducible factors, without imposing cuspidality on them.

## References

- Carmon2023, §5.1, branching tables (5.1)–(5.2), and Lemmas 5.2–5.4
(cuspidal Speh and Steinberg
  induction).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

/-- Ordered irreducible characters on positive general-linear blocks, together with their ambient
coordinates. -/
structure IrreducibleInducingData (F K : Type*) [Field F] [Field K] (n : ℕ) where
  /-- The positive block decomposition supporting the irreducible inducing factors. -/
  blocks : BlockDecomposition n
  positive : ∀ i, 0 < blocks.size i
  /-- The irreducible character chosen on each general-linear block. -/
  characters : ∀ i, IrreducibleCharacter K (GeneralLinear (blocks.size i) F)

namespace IrreducibleInducingData

variable {F K : Type*} [Field F] [Field K] {n : ℕ}

/-- The chosen representation affording the irreducible character of a block. -/
abbrev factors (D : IrreducibleInducingData F K n) (i : Fin D.blocks.length) :=
  (D.characters i).representation

/-- The induced-function carrier for the irreducible factors. -/
abbrev Space (D : IrreducibleInducingData F K n) := InducedSpace D.blocks.parabolic
  ((externalTensorFamily D.factors).comp D.blocks.projection)

/-- Parabolically induce the external tensor product of the irreducible factors. -/
abbrev induced (D : IrreducibleInducingData F K n) :
    Representation K (GeneralLinear n F) D.Space :=
  D.blocks.induction (externalTensorFamily D.factors)

/-- The actual induced-function representation, with its carrier bundled. -/
def inducedRep (D : IrreducibleInducingData F K n) : Rep K (GeneralLinear n F) :=
  Rep.of (X := D.Space) D.induced

theorem inducedRep_character (D : IrreducibleInducingData F K n) :
    D.inducedRep.ρ.character = Representation.character (V := D.Space) D.induced := rfl

instance inducedRep_finite [Finite F] (D : IrreducibleInducingData F K n) :
    Module.Finite K D.inducedRep := by
  let := Fintype.ofFinite (GeneralLinear n F)
  change Module.Finite K D.Space
  exact Module.Finite.of_injective (Submodule.subtype _) Subtype.val_injective

/-- The inducing classes in their original order, including their degrees. -/
def word (D : IrreducibleInducingData F K n) : List (GeneralLinearIrreducible F K) :=
  List.ofFn (fun i => ⟨D.blocks.size i, D.characters i⟩)

@[simp] theorem length_word (D : IrreducibleInducingData F K n) :
    D.word.length = D.blocks.length := List.length_ofFn

theorem word_degree_sum (D : IrreducibleInducingData F K n) :
    (D.word.map Sigma.fst).sum = n := by
  rw [word, List.map_ofFn, List.sum_ofFn]
  exact D.blocks.sum_size

/-- Forget only the cuspidality proofs of a cuspidal inducing datum. -/
def ofCuspidal (D : CuspidalData F K n) : IrreducibleInducingData F K n where
  blocks := D.blocks
  positive := D.positive
  characters := D.characters

@[simp] theorem ofCuspidal_induced_character (D : CuspidalData F K n) :
    Representation.character (V := (ofCuspidal D).Space) (ofCuspidal D).induced =
      Representation.character (V := D.Space) D.induced := rfl

/-- A single arbitrary irreducible, as required for the first factor in Lemma 5.4. -/
def single (hn : 0 < n) (χ : IrreducibleCharacter K (GeneralLinear n F)) :
    IrreducibleInducingData F K n where
  blocks := BlockDecomposition.single n
  positive _ := hn
  characters _ := χ

theorem single_character (hn : 0 < n)
    (χ : IrreducibleCharacter K (GeneralLinear n F)) :
    Representation.character (V := (single hn χ).Space) (single hn χ).induced = χ.val := by
  funext g
  change Representation.character (V := (single hn χ).Space)
    ((BlockDecomposition.single n).induction
    (externalTensorFamily (fun _ : Fin 1 => χ.representation))) g = _
  erw [BlockDecomposition.single_induction_character, externalTensorFamily_character]
  simp only [IrreducibleCharacter.representation_character]
  change (∏ _ : Fin 1, χ.val g) = χ.val g
  simp

@[simp] theorem single_word (hn : 0 < n)
    (χ : IrreducibleCharacter K (GeneralLinear n F)) :
    (single hn χ).word = [⟨n, χ⟩] := by
  simp [word, single, BlockDecomposition.single]

end IrreducibleInducingData

end FiniteGeneralLinear
