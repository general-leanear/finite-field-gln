module

public import FiniteGeneralLinear.Whittaker.Derivatives.DerivativeWhittaker
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.InductionTensorFamily
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Inverting the character in the
Bernstein--Zelevinsky functors

The diagonal element `diag(-I,1)` exchanges the two radical characters and
commutes with the embedded smaller mirabolic group.

## References

- Related inverse-character duality for derivatives: Carmon2023,
§6.1.2; Math738Lectures, Chapter
  6, derivative-duality exercise.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F V : Type*} [Field F] {n : ℕ} [AddCommGroup V] [Module ℂ V]

/-- Scalar negation in a general linear group. -/
def negativeIdentity (n : ℕ) : GeneralLinear n F := diagonalUnit (fun _ => -1)

@[simp] theorem negativeIdentity_mul_self (n : ℕ) :
    negativeIdentity (F := F) n * negativeIdentity n = 1 := by
  apply Units.ext
  simp [negativeIdentity, diagonalUnit, Matrix.diagonal_mul_diagonal]

theorem negativeIdentity_comm (g : GeneralLinear n F) :
    negativeIdentity n * g = g * negativeIdentity n := by
  apply Units.ext
  ext i j
  change ((Matrix.diagonal (fun _ => (-1 : F)) * g.val : Matrix (Fin n) (Fin n) F) i j) =
    ((g.val * Matrix.diagonal (fun _ => (-1 : F)) : Matrix (Fin n) (Fin n) F) i j)
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- The mirabolic element reversing every radical column. -/
def mirabolicSign (n : ℕ) : mirabolic (F := F) n := mirabolicSection (negativeIdentity n)

@[simp] theorem mirabolicSign_mul_self (n : ℕ) :
    mirabolicSign (F := F) n * mirabolicSign n = 1 := by
  rw [mirabolicSign, ← map_mul, negativeIdentity_mul_self, map_one]

theorem mirabolicSign_section (g : GeneralLinear n F) :
    mirabolicSection g * mirabolicSign n = mirabolicSign n * mirabolicSection g := by
  simp only [mirabolicSign, ← map_mul, negativeIdentity_comm]

theorem radical_mirabolicSign (x : Fin n → F) :
    radicalEmbedding (Multiplicative.ofAdd x) * mirabolicSign n =
      mirabolicSign n * radicalEmbedding (Multiplicative.ofAdd (-x)) := by
  have he := mirabolic_section_radical (negativeIdentity (F := F) n) (-x)
  simpa [negativeIdentity, diagonalUnit, Matrix.mulVec_diagonal, mirabolicSign] using he.symm

theorem mirabolicSign_mem_phiMinus (ψ : AddChar F ℂ)
    (π : Representation ℂ (mirabolic (F := F) (n + 1)) V) (v : PhiMinusSpace ψ π) :
    π (mirabolicSign (n + 1)) v.val ∈ PhiMinusSpace (-ψ) π := by
  apply (mem_phiMinusSpace_iff _ _ _).mpr
  intro x
  have he : radicalEmbedding x * mirabolicSign (n + 1) =
      mirabolicSign (n + 1) * radicalEmbedding (Multiplicative.ofAdd (-x.toAdd)) :=
    radical_mirabolicSign x.toAdd
  rw [← Module.End.mul_apply, ← π.map_mul, he,
    π.map_mul, Module.End.mul_apply]
  rw [(mem_phiMinusSpace_iff ψ π v.val).mp v.property, map_smul]
  rfl

/-- The diagonal action exchanges the two character eigenspaces. -/
def phiMinusSignLinearEquiv (ψ : AddChar F ℂ)
    (π : Representation ℂ (mirabolic (F := F) (n + 1)) V) :
    PhiMinusSpace ψ π ≃ₗ[ℂ] PhiMinusSpace (-ψ) π :=
    { toFun := fun v => ⟨π (mirabolicSign (n + 1)) v.val, mirabolicSign_mem_phiMinus ψ π v⟩
      invFun := fun v => ⟨π (mirabolicSign (n + 1)) v.val, by
        simpa only [neg_neg] using mirabolicSign_mem_phiMinus (-ψ) π v⟩
      left_inv := fun v => by
        apply Subtype.ext
        change π (mirabolicSign (n + 1)) (π (mirabolicSign (n + 1)) v.val) = v.val
        rw [← Module.End.mul_apply, ← π.map_mul, mirabolicSign_mul_self, π.map_one]
        rfl
      right_inv := fun v => by
        apply Subtype.ext
        change π (mirabolicSign (n + 1)) (π (mirabolicSign (n + 1)) v.val) = v.val
        rw [← Module.End.mul_apply, ← π.map_mul, mirabolicSign_mul_self, π.map_one]
        rfl
      map_add' := fun v w => Subtype.ext (map_add _ _ _)
      map_smul' := fun c v => Subtype.ext (map_smul _ _ _) }

@[simp] theorem phiMinusSignLinearEquiv_apply (ψ : AddChar F ℂ)
    (π : Representation ℂ (mirabolic (F := F) (n + 1)) V) (v : PhiMinusSpace ψ π) :
    (phiMinusSignLinearEquiv ψ π v).val = π (mirabolicSign (n + 1)) v.val := rfl

theorem phiMinusSignLinearEquiv_intertwining (ψ : AddChar F ℂ)
    (π : Representation ℂ (mirabolic (F := F) (n + 1)) V)
    (g : mirabolic (F := F) n) (v : PhiMinusSpace ψ π) :
    phiMinusSignLinearEquiv ψ π (phiMinus ψ π g v) =
      phiMinus (-ψ) π g (phiMinusSignLinearEquiv ψ π v) := by
  apply Subtype.ext
  calc
    _ = π (mirabolicSign (n + 1)) (phiMinus ψ π g v).val := rfl
    _ = π (mirabolicSign (n + 1)) (π (mirabolicSection g.val) v.val) :=
      congrArg (π (mirabolicSign (n + 1))) (phiMinus_apply ψ π g v)
    _ = π (mirabolicSection g.val) (π (mirabolicSign (n + 1)) v.val) := by
      rw [← Module.End.mul_apply, ← π.map_mul, ← Module.End.mul_apply, ← π.map_mul,
        mirabolicSign_section]
    _ = _ := (phiMinus_apply (-ψ) π g (phiMinusSignLinearEquiv ψ π v)).symm

/-- An explicit equivalence between the character derivatives for `ψ` and `-ψ`. -/
def phiMinusSignEquiv (ψ : AddChar F ℂ)
    (π : Representation ℂ (mirabolic (F := F) (n + 1)) V) :
    Representation.Equiv (phiMinus ψ π) (phiMinus (-ψ) π) :=
  Representation.Equiv.mk (phiMinusSignLinearEquiv ψ π)
    (fun g => LinearMap.ext (phiMinusSignLinearEquiv_intertwining ψ π g))

/-- Character induction is independent of replacing `ψ` by its inverse. -/
def phiPlusSignEquiv [Finite F] [Module.Finite ℂ V] (ψ : AddChar F ℂ)
    (σ : Representation ℂ (mirabolic (F := F) n) V) :
    Representation.Equiv (phiPlus ψ σ) (phiPlus (-ψ) σ) := by
  apply Classical.choice
  apply representation_equiv_of_multiplicities_eq
  intro χ
  unfold multiplicity
  rw [(phiMinusPlusAdjunction ψ χ.representation σ).finrank_eq,
    (phiMinusPlusAdjunction (-ψ) χ.representation σ).finrank_eq]
  exact finrank_intertwining_character_congr_left σ _ _
    (Representation.char_iso (phiMinusSignEquiv ψ χ.representation))

end FiniteGeneralLinear.Whittaker
