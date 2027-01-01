module

public import FiniteGeneralLinear.Whittaker.Models.Basic
public import FiniteGeneralLinear.ParabolicInduction.Blocks.Transpose
public import FiniteGeneralLinear.FiniteGroup.Characters.CharacterEquivalence
public import Mathlib.Data.Fin.Rev

/-! # Transpose, inverse transpose, and the long Weyl element

## References

- Carmon2023, §4.2, Whittaker and contragredient models;
Roditty2010, §2.4, pp. 9–12;
  Math738Lectures, Chapter 6, §“Whittaker model of contragredient”; related property:
  SoudryZelingher2023, §3B2.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F : Type*} [Field F] {n : ℕ}

theorem transpose_mul (g h : GeneralLinear n F) :
    generalLinearTranspose (g * h) = generalLinearTranspose h * generalLinearTranspose g :=
  Units.ext (Matrix.transpose_mul g.val h.val)

@[simp]
theorem transpose_inv (g : GeneralLinear n F) :
    generalLinearTranspose g⁻¹ = (generalLinearTranspose g)⁻¹ := by
  apply Units.ext
  rfl

@[simp]
theorem transpose_one : generalLinearTranspose (1 : GeneralLinear n F) = 1 :=
  Units.ext Matrix.transpose_one

/-- The inverse-transpose automorphism of the general linear group. -/
def inverseTranspose : GeneralLinear n F ≃* GeneralLinear n F where
  toFun g := generalLinearTranspose g⁻¹
  invFun g := generalLinearTranspose g⁻¹
  left_inv g := by simp
  right_inv g := by simp
  map_mul' g h := by rw [mul_inv_rev, transpose_mul]

@[simp]
theorem inverseTranspose_twice (g : GeneralLinear n F) :
    inverseTranspose (inverseTranspose g) = g := inverseTranspose.left_inv g

/-- Contragredients are pullbacks by inverse transpose. -/
theorem dual_equiv_inverseTranspose [Finite F] {V : Type*} [AddCommGroup V]
    [Module ℂ V] [Module.Finite ℂ V] (π : Representation ℂ (GeneralLinear n F) V) :
    Nonempty (π.dual.Equiv (π.comp inverseTranspose.toMonoidHom)) := by
  apply (representation_equiv_iff_character_eq _ _).mpr
  funext g
  rw [Representation.char_dual]
  exact (generalLinearTranspose_character π g⁻¹).symm

/-- The anti-diagonal permutation matrix. -/
def longWeyl : GeneralLinear n F := permutationMatrix Fin.revPerm

@[simp]
theorem longWeyl_inv : (longWeyl (F := F) (n := n))⁻¹ = longWeyl := by
  rw [longWeyl, ← map_inv]
  rfl

@[simp]
theorem longWeyl_mul_self : (longWeyl (F := F) (n := n)) * longWeyl = 1 := by
  nth_rw 1 [← longWeyl_inv]
  exact inv_mul_cancel _

theorem longWeyl_conjugate (A : Matrix (Fin n) (Fin n) F) :
    (longWeyl (F := F)).val * A * longWeyl.val = A.submatrix Fin.rev Fin.rev :=
  permutationMatrix_conjugate Fin.revPerm A

@[simp]
theorem longWeyl_transpose : generalLinearTranspose (longWeyl (F := F) (n := n)) = longWeyl := by
  apply Units.ext
  ext i j
  simp only [generalLinearTranspose_val, Matrix.transpose_apply, longWeyl, permutationMatrix_apply]
  have he : (j = i.rev) ↔ (i = j.rev) := by
    constructor <;> intro h <;> simpa using congrArg Fin.rev h.symm
  simp only [Fin.revPerm_apply, he]

@[simp]
theorem inverseTranspose_longWeyl : inverseTranspose (longWeyl (F := F) (n := n)) = longWeyl := by
  change generalLinearTranspose (longWeyl⁻¹) = _
  simp

/-- Reflection across the anti-diagonal, the Gelfand--Graev anti-involution. -/
def reflection (g : GeneralLinear n F) : GeneralLinear n F :=
  longWeyl * generalLinearTranspose g * longWeyl

theorem reflection_entry (g : GeneralLinear n F) (i j : Fin n) :
    (reflection g).val i j = g.val j.rev i.rev := by
  change ((longWeyl (F := F) (n := n)).val * g.val.transpose * longWeyl.val :
    Matrix (Fin n) (Fin n) F) i j = _
  rw [longWeyl_conjugate]
  rfl

theorem reflection_mul (g h : GeneralLinear n F) :
    reflection (g * h) = reflection h * reflection g := by
  simp only [reflection, transpose_mul]
  symm
  calc
    longWeyl * generalLinearTranspose h * longWeyl *
        (longWeyl * generalLinearTranspose g * longWeyl) =
      longWeyl * generalLinearTranspose h * (longWeyl * longWeyl) *
        generalLinearTranspose g * longWeyl := by group
    _ = longWeyl * (generalLinearTranspose h * generalLinearTranspose g) * longWeyl := by
      simp only [longWeyl_mul_self, mul_one, mul_assoc]

@[simp]
theorem reflection_twice (g : GeneralLinear n F) : reflection (reflection g) = g := by
  apply Units.ext
  ext i j
  simp only [reflection_entry, Fin.rev_rev]

@[simp]
theorem reflection_one : reflection (1 : GeneralLinear n F) = 1 := by
  simp [reflection]

@[simp]
theorem reflection_inv (g : GeneralLinear n F) : reflection g⁻¹ = (reflection g)⁻¹ := by
  simp [reflection, mul_inv_rev, mul_assoc]

/-- The involutive antiautomorphism `g ↦ w₀ gᵀ w₀`, regarded as an equivalence of types. -/
def reflectionEquiv : GeneralLinear n F ≃ GeneralLinear n F :=
  ⟨reflection, reflection, reflection_twice, reflection_twice⟩

theorem reflection_mem_upperUnipotent (u : upperUnipotent (F := F) n) :
    reflection u.val ∈ upperUnipotent n := by
  apply (mem_upperUnipotent_iff _).mpr
  constructor
  · intro i j hij
    rw [reflection_entry]
    exact upperUnipotent_below u _ _ (Fin.rev_lt_rev.mpr hij)
  · intro i
    rw [reflection_entry, upperUnipotent_diag]

/-- Reflection reverses the order of the simple roots. -/
def simpleRootsReflection : SimpleRoots n ≃ SimpleRoots n where
  toFun p := ⟨(p.val.2.rev, p.val.1.rev), by
    have hp := p.property
    simp only [Fin.val_rev]
    have := p.val.2.isLt
    omega⟩
  invFun p := ⟨(p.val.2.rev, p.val.1.rev), by
    have hp := p.property
    simp only [Fin.val_rev]
    have := p.val.2.isLt
    omega⟩
  left_inv p := by apply Subtype.ext; simp
  right_inv p := by apply Subtype.ext; simp

theorem simpleRootSum_reflection (g : GeneralLinear n F) :
    simpleRootSum (reflection g).val = simpleRootSum g.val := by
  unfold simpleRootSum
  simp only [reflection_entry]
  exact simpleRootsReflection.sum_comp (fun p => g.val p.val.1 p.val.2)

/-- Inverse reflection acts as an automorphism on the upper unipotent subgroup. -/
def unipotentInverseReflection :
    upperUnipotent (F := F) n ≃* upperUnipotent (F := F) n where
  toFun u := ⟨reflection u.val⁻¹, reflection_mem_upperUnipotent u⁻¹⟩
  invFun u := ⟨reflection u.val⁻¹, reflection_mem_upperUnipotent u⁻¹⟩
  left_inv u := by apply Subtype.ext; simp
  right_inv u := by apply Subtype.ext; simp
  map_mul' u v := by apply Subtype.ext; simp [mul_inv_rev, reflection_mul]

@[simp]
theorem character_inverseReflection (ψ : AddChar F ℂ) (u : upperUnipotent (F := F) n) :
    character ψ (unipotentInverseReflection u) = (character ψ u)⁻¹ := by
  change character ψ ⟨reflection u.val⁻¹, _⟩ = (character ψ u)⁻¹
  have he : character ψ ⟨reflection u.val⁻¹, reflection_mem_upperUnipotent u⁻¹⟩ =
      character ψ u⁻¹ := by
    apply Units.ext
    simp only [character_val, simpleRootSum_reflection, Subgroup.coe_inv]
  exact he.trans (map_inv _ _)

@[simp]
theorem character_neg (ψ : AddChar F ℂ) : character (n := n) (-ψ) = (character ψ)⁻¹ := by
  apply MonoidHom.ext
  intro u
  apply Units.ext
  simp [character_val, AddChar.map_neg_eq_inv]

end FiniteGeneralLinear.Whittaker
