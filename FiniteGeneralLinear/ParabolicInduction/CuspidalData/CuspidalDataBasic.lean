module

public import FiniteGeneralLinear.ParabolicInduction.CuspidalData.CuspidalData
public import FiniteGeneralLinear.ParabolicInduction.Products.SingleBlockInduction

/-!
# Single and empty cuspidal supports

## References

- Carmon2023, §5.1, branching tables (5.1)–(5.2), and Lemmas 5.2–5.4
(cuspidal Speh and Steinberg
  induction).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.CuspidalData

variable {F k : Type*} [Field F] [Field k] {n : ℕ}

/-- A positive-degree cuspidal irreducible is inducing data by itself. -/
def single (hn : 0 < n) (χ : IrreducibleCharacter k (GeneralLinear n F))
    (hχ : IsCuspidal χ.representation) : CuspidalData F k n where
  blocks := BlockDecomposition.single n
  positive _ := hn
  characters _ := χ
  cuspidal _ := hχ

/-- Empty inducing data in degree zero. -/
def empty : CuspidalData F k 0 where
  blocks := BlockDecomposition.ofComposition (Composition.ones 0)
  positive i := Fin.elim0 i
  characters i := Fin.elim0 i
  cuspidal i := Fin.elim0 i

variable [Finite F] [CharZero k] [IsAlgClosed k]

omit [Finite F] [CharZero k] [IsAlgClosed k] in
/-- The one-factor product has the original irreducible character. -/
theorem single_character (hn : 0 < n) (χ : IrreducibleCharacter k (GeneralLinear n F))
    (hχ : IsCuspidal χ.representation) :
    Representation.character (V := (single hn χ hχ).Space) (single hn χ hχ).induced = χ.val := by
  funext g
  change Representation.character (V := (single hn χ hχ).Space)
    ((BlockDecomposition.single n).induction
    (externalTensorFamily (fun _ : Fin 1 => χ.representation))) g = _
  erw [BlockDecomposition.single_induction_character, externalTensorFamily_character]
  simp only [IrreducibleCharacter.representation_character]
  change (∏ _ : Fin 1, χ.val g) = χ.val g
  simp

variable {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- A cuspidal irreducible is supported by its own one-factor inducing data. -/
theorem exists_support_of_isCuspidal (hn : 0 < n)
    (ρ : Representation k (GeneralLinear n F) V) [Representation.IsIrreducible ρ]
    (hρ : IsCuspidal ρ) : ∃ D : CuspidalData F k n, D.Supports ρ := by
  let χ := IrreducibleCharacter.ofRepresentation ρ
  obtain ⟨e⟩ := (irreducible_equiv_iff_character_eq ρ χ.representation).mpr (by
    rw [IrreducibleCharacter.representation_character]; rfl)
  let D := single hn χ (hρ.of_equiv e)
  refine ⟨D, ?_⟩
  apply IsSubrepresentation.of_equiv (V := V) (W := D.Space)
  apply Classical.choice
  apply (representation_equiv_iff_character_eq (V := V) (W := D.Space) ρ D.induced).mpr
  rw [single_character]
  rfl

omit [Finite F] [CharZero k] [IsAlgClosed k] in
/-- The empty cuspidal product has character one. -/
theorem empty_character : Representation.character
    (V := (empty (F := F) (k := k)).Space) (empty (F := F) (k := k)).induced = 1 := by
  funext g
  let D := (empty (F := F) (k := k)).blocks
  have hD : D.active.card ≤ 1 := by
    have h : D.active.card ≤ Fintype.card (Fin 0) := Finset.card_le_univ _
    simpa using le_trans h (by simp)
  rw [Representation.char_iso
    (D.inductionSingleBlockEquiv hD (externalTensorFamily empty.factors))]
  change (externalTensorFamily empty.factors).character ((D.embeddingEquiv hD).symm g) = 1
  rw [externalTensorFamily_character]
  exact Finset.prod_eq_one (fun i _ => Fin.elim0 i)

/-- The degree-zero irreducible is supported by the empty multiset. -/
theorem empty_supports (ρ : Representation k (GeneralLinear 0 F) V)
    [Representation.IsIrreducible ρ] : (empty (F := F) (k := k)).Supports ρ := by
  apply IsSubrepresentation.of_equiv (V := V) (W := (empty (F := F) (k := k)).Space)
  apply Classical.choice
  apply (representation_equiv_iff_character_eq (V := V)
    (W := (empty (F := F) (k := k)).Space) ρ empty.induced).mpr
  rw [empty_character]
  funext g
  let : IsMulCommutative (GeneralLinear 0 F) :=
    IsMulCommutative.of_comm (fun _ _ => Subsingleton.elim _ _)
  rw [Subsingleton.elim g 1, Representation.char_one,
    Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative ρ]
  simp only [Nat.cast_one, Pi.one_apply]

end FiniteGeneralLinear.CuspidalData
