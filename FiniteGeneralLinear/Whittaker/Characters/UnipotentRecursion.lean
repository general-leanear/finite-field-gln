module

public import FiniteGeneralLinear.Whittaker.Derivatives.Cardinality

/-! # Removing the last row and column of a Whittaker character

## References

- Carmon2023, §6.1.2; Math738Lectures, Theorem 6.8 and the
Whittaker-derivative discussion;
  Moshe2008, Chapter 6.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F : Type*} [Field F] {n : ℕ}

/-- The simple roots in degree `n+1`, indexed by their starting position. -/
def simpleRootsSuccEquiv (n : ℕ) : SimpleRoots (n + 1) ≃ Fin n where
  toFun p := ⟨p.val.1.val, by have := p.val.2.isLt; have := p.property; omega⟩
  invFun i := ⟨(i.castSucc, i.succ), rfl⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact Fin.ext p.property
  right_inv _ := rfl

theorem simpleRootSum_succ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) :
    simpleRootSum A = ∑ i : Fin n, A i.castSucc i.succ := by
  unfold simpleRootSum
  exact (Equiv.sum_comp (simpleRootsSuccEquiv n).symm
    (fun p : SimpleRoots (n + 1) => A p.val.1 p.val.2)).symm

theorem simpleRootSum_affine (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (x : Fin (n + 1) → F) :
    simpleRootSum (affineMatrix A x) = simpleRootSum A + x (Fin.last n) := by
  rw [simpleRootSum_succ, Fin.sum_univ_castSucc, simpleRootSum_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    exact affineMatrix_corner A x i.castSucc i.succ
  · exact affineMatrix_column A x (Fin.last n)

/-- The block diagonal embedding of the upper unipotent group. -/
def unipotentSection : upperUnipotent (F := F) n →* upperUnipotent (F := F) (n + 1) :=
  ((((mirabolic n).subtype).comp mirabolicSection).comp (upperUnipotent n).subtype).codRestrict
    (upperUnipotent (n + 1)) (fun u => affineElement_mem_upperUnipotent u 0)

/-- The last-column radical inside the upper unipotent group. -/
def unipotentRadicalEmbedding : Multiplicative (Fin n → F) →*
    upperUnipotent (F := F) (n + 1) :=
  (((mirabolic n).subtype).comp radicalEmbedding).codRestrict
    (upperUnipotent (n + 1)) (fun x => affineElement_mem_upperUnipotent 1 x.toAdd)

/-- Taking the upper-left corner of an upper unipotent matrix. -/
def unipotentCorner : upperUnipotent (F := F) (n + 1) →* upperUnipotent (F := F) n where
  toFun u := (unipotentCornerEquiv u).1
  map_one' := by
    apply Subtype.ext
    exact mirabolicQuotient.map_one
  map_mul' u v := by
    apply Subtype.ext
    exact mirabolicQuotient.map_mul
      ⟨u.val, upperUnipotent_le_mirabolic u.property⟩
      ⟨v.val, upperUnipotent_le_mirabolic v.property⟩

theorem unipotent_factor (u : upperUnipotent (F := F) (n + 1)) :
    unipotentRadicalEmbedding (Multiplicative.ofAdd (unipotentCornerEquiv u).2) *
      unipotentSection (unipotentCorner u) = u := by
  apply Subtype.ext
  exact congrArg (fun g : mirabolic (F := F) n => g.val)
    (mirabolic_factor ⟨u.val, upperUnipotent_le_mirabolic u.property⟩)

@[simp] theorem character_unipotentSection (ψ : AddChar F ℂ)
    (u : upperUnipotent (F := F) n) :
    character ψ (unipotentSection u) = character ψ u := by
  apply Units.ext
  change ψ (simpleRootSum (affineMatrix u.val.val 0)) = ψ (simpleRootSum u.val.val)
  cases n with
  | zero =>
    rw [simpleRootSum_succ]
    simp [simpleRootSum]
  | succ n => rw [simpleRootSum_affine]; simp

theorem character_unipotentRadical (ψ : AddChar F ℂ)
    (x : Multiplicative (Fin (n + 1) → F)) :
    (character ψ (unipotentRadicalEmbedding x) : ℂ) = ψ (x.toAdd (Fin.last n)) := by
  change ψ (simpleRootSum (affineMatrix 1 x.toAdd)) = _
  rw [simpleRootSum_affine, simpleRootSum_one, zero_add]

end FiniteGeneralLinear.Whittaker
