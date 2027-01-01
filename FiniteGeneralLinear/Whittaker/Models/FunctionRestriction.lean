module

public import FiniteGeneralLinear.Whittaker.Characters.InitialBlock

/-! # Restrictions and radical translations of Whittaker functions

## References

- Related restriction of induced functions to the mirabolic: Math738Lectures, Lemma
  7.12; Moshe2008, Chapter 6.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F : Type*} [Field F] {m n : ℕ}

/-- Restriction along an initial block preserves the nondegenerate unipotent character. -/
def whittakerFunctionRestrict (h : m ≤ n) (ψ : AddChar F ℂ) :
    InducedSpace (upperUnipotent n) (characterRepresentation (character ψ)) →ₗ[ℂ]
      InducedSpace (upperUnipotent m) (characterRepresentation (character ψ)) where
  toFun W := ⟨fun g => W.val (firstBlockEmbedding h g), by
    intro u g
    have he := W.property (unipotentFirstBlock h u) (firstBlockEmbedding h g)
    change W.val (firstBlockEmbedding h u.val * firstBlockEmbedding h g) =
      (character ψ (unipotentFirstBlock h u) : ℂ) * W.val (firstBlockEmbedding h g) at he
    change W.val (firstBlockEmbedding h (u.val * g)) =
      (character ψ u : ℂ) * W.val (firstBlockEmbedding h g)
    rw [map_mul, he, character_unipotentFirstBlock]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restricting a Whittaker function evaluates it on the leading-block embedding. -/
@[simp] theorem whittakerFunctionRestrict_apply (h : m ≤ n) (ψ : AddChar F ℂ)
    (W : InducedSpace (upperUnipotent n) (characterRepresentation (character ψ)))
    (g : GeneralLinear m F) :
    (whittakerFunctionRestrict h ψ W).val g = W.val (firstBlockEmbedding h g) := rfl

/-- On the inertia subgroup, right translation by a last-column radical has its
prescribed scalar.
-/
theorem whittakerFunction_right_radical (ψ : AddChar F ℂ)
    (W : InducedSpace (upperUnipotent (n + 1 + 1)) (characterRepresentation (character ψ)))
    (g : mirabolicInertia (F := F) n) (x : Fin (n + 1) → F) :
    W.val (g.val.val * (radicalEmbedding (Multiplicative.ofAdd x)).val) =
      ψ (x (Fin.last n)) * W.val g.val.val := by
  let y := (mirabolicQuotient g.val).val.mulVec x
  have hy : y (Fin.last n) = x (Fin.last n) := by
    change dotProduct ((mirabolicQuotient g.val).val (Fin.last n)) x = _
    rw [show (mirabolicQuotient g.val).val (Fin.last n) =
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (Fin.last n) from g.property]
    exact congrFun (Matrix.one_mulVec x) (Fin.last n)
  have he := congrArg Subtype.val (mirabolic_radical_commute g.val x)
  change g.val.val * (radicalEmbedding (Multiplicative.ofAdd x)).val =
    (unipotentRadicalEmbedding (Multiplicative.ofAdd y)).val * g.val.val at he
  rw [he]
  have hw := W.property (unipotentRadicalEmbedding (Multiplicative.ofAdd y)) g.val.val
  change W.val ((unipotentRadicalEmbedding (Multiplicative.ofAdd y)).val * g.val.val) =
    (character ψ (unipotentRadicalEmbedding (Multiplicative.ofAdd y)) : ℂ) * W.val g.val.val at hw
  rw [hw, character_unipotentRadical]
  exact congrArg (fun z : F => ψ z * W.val g.val.val) hy

end FiniteGeneralLinear.Whittaker
