module

public import FiniteGeneralLinear.Whittaker.Characters.InitialBlock
public import FiniteGeneralLinear.Whittaker.Characters.Involution

/-! # The final general linear block and its Whittaker character

## References

- Related last-block support in the parabolic Whittaker model: Math738Lectures, Theorem 6.10 and
  its proof.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F : Type*} [Field F] {m n : ℕ}

/-- Place a matrix in the final block, obtained by reflecting the initial embedding twice. -/
def lastBlockEmbedding (h : m ≤ n) : GeneralLinear m F →* GeneralLinear n F where
  toFun g := reflection (firstBlockEmbedding h (reflection g))
  map_one' := by simp
  map_mul' g k := by simp only [reflection_mul, map_mul]

theorem lastBlockEmbedding_entry (h : m ≤ n) (g : GeneralLinear m F) (i j : Fin n) :
    (lastBlockEmbedding h g).val i j =
      if he : n - m ≤ i.val ∧ n - m ≤ j.val then
        g.val ⟨i.val - (n - m), by omega⟩ ⟨j.val - (n - m), by omega⟩
      else (1 : Matrix (Fin n) (Fin n) F) i j := by
  change (reflection (firstBlockEmbedding h (reflection g))).val i j = _
  rw [reflection_entry, firstBlockEmbedding_entry]
  by_cases hi : n - m ≤ i.val ∧ n - m ≤ j.val
  · have hj : j.rev.val < m ∧ i.rev.val < m := by simp only [Fin.val_rev]; omega
    rw [dite_eq_left hj, dite_eq_left hi, reflection_entry]
    apply congrArg₂ g.val <;> apply Fin.ext <;> simp only [Fin.val_rev] <;> omega
  · have hj : ¬ (j.rev.val < m ∧ i.rev.val < m) := by simp only [Fin.val_rev]; omega
    rw [dite_eq_right hj, dite_eq_right hi]
    simp [Matrix.one_apply, eq_comm]

/-- Embed an upper unipotent matrix in the last diagonal block, with identity on the initial
coordinates. -/
def unipotentLastBlock (h : m ≤ n) (u : upperUnipotent (F := F) m) :
    upperUnipotent (F := F) n :=
  ⟨lastBlockEmbedding h u.val,
    reflection_mem_upperUnipotent
      (unipotentFirstBlock h ⟨reflection u.val, reflection_mem_upperUnipotent u⟩)⟩

theorem character_unipotentLastBlock (h : m ≤ n) (ψ : AddChar F ℂ)
    (u : upperUnipotent (F := F) m) :
    character ψ (unipotentLastBlock h u) = character ψ u := by
  have he : character ψ (unipotentLastBlock h u) =
      character ψ (unipotentFirstBlock h
        ⟨reflection u.val, reflection_mem_upperUnipotent u⟩) := by
    apply Units.ext
    simp only [character_val, unipotentLastBlock, lastBlockEmbedding,
      MonoidHom.coe_mk, OneHom.coe_mk, simpleRootSum_reflection]
    rfl
  rw [he, character_unipotentFirstBlock]
  apply Units.ext
  simp only [character_val, simpleRootSum_reflection]

end FiniteGeneralLinear.Whittaker
