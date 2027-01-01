module

public import FiniteGeneralLinear.FiniteGroup.Representations.RepresentationEquivalences
public import Mathlib.RepresentationTheory.Character

/-!
# The finite set of irreducible characters

Irreducible characters are realized by matrix representations in a finite basis.
Schur orthogonality makes this a finite type and identifies its elements with
isomorphism classes of finite-dimensional irreducible representations. Thus the
sums over irreducibles in the tabular formula have a concrete finite index type.

## References

- Related irreducible-character indexing and decomposition:
Carmon2023, §2.1, Theorem 2.5; Theorem
  3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped BigOperators

variable {k G : Type*} [Field k] [Group G]

/-- An irreducible character, recorded as a function to avoid choosing an isomorphism quotient. -/
def IrreducibleCharacter (k G : Type*) [Field k] [Group G] :=
  {χ : G → k // ∃ d : ℕ, ∃ ρ : Representation k G (Fin d → k),
    Representation.IsIrreducible ρ ∧ ρ.character = χ}

namespace IrreducibleCharacter

/-- The dimension of a chosen matrix realization. -/
def dimension (χ : IrreducibleCharacter k G) : ℕ := χ.property.choose

/-- A matrix realization of an irreducible character. -/
def representation (χ : IrreducibleCharacter k G) : Representation k G (Fin χ.dimension → k) :=
  χ.property.choose_spec.choose

instance (χ : IrreducibleCharacter k G) : Representation.IsIrreducible χ.representation :=
  χ.property.choose_spec.choose_spec.1

@[simp]
theorem representation_character (χ : IrreducibleCharacter k G) :
    χ.representation.character = χ.val := χ.property.choose_spec.choose_spec.2

/-- Every finite-dimensional irreducible representation supplies an irreducible character. -/
def ofRepresentation {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (ρ : Representation k G V) [Representation.IsIrreducible ρ] : IrreducibleCharacter k G := by
  let e := (Module.finBasis k V).equivFun
  exact ⟨ρ.character, Module.finrank k V, transportRepresentation ρ e,
    (irreducible_equiv_iff (transportRepresentationEquiv ρ e)).mp inferInstance,
    (Representation.char_iso (transportRepresentationEquiv ρ e)).symm⟩

@[simp]
theorem ofRepresentation_val {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (ρ : Representation k G V) [Representation.IsIrreducible ρ] :
    (ofRepresentation ρ).val = ρ.character := rfl

/-- Two chosen realizations are equivalent precisely when their character indices agree. -/
theorem representation_equiv_iff (χ ψ : IrreducibleCharacter k G) :
    Nonempty (χ.representation.Equiv ψ.representation) ↔ χ = ψ := by
  constructor
  · rintro ⟨e⟩
    apply Subtype.ext
    simpa only [representation_character] using Representation.char_iso e
  · intro h
    subst ψ
    exact ⟨Representation.Equiv.refl _⟩

/-- In nonmodular characteristic an irreducible character is not the zero function. -/
theorem val_ne_zero_of_card_ne_zero [Finite G] [IsAlgClosed k]
    (χ : IrreducibleCharacter k G) (hcard : (Nat.card G : k) ≠ 0) : χ.val ≠ 0 := by
  classical
  let := Fintype.ofFinite G
  let : Invertible (Nat.card G : k) := invertibleOfNonzero hcard
  have hone : (Nat.card G : k)⁻¹ * ∑ g, χ.val g * χ.val g⁻¹ = 1 := by
    have he : Nonempty (χ.representation.Equiv χ.representation) :=
      ⟨Representation.Equiv.refl _⟩
    simpa only [representation_character, ite_eq_left he, Nat.cast_one] using
      Representation.char_orthonormal χ.representation χ.representation
  intro hzero
  rw [hzero] at hone
  simp at hone

variable [Fintype G] [CharZero k] [IsAlgClosed k]

/-- Pairing with a fixed character is a linear functional on all functions on the group. -/
def coefficient (χ : IrreducibleCharacter k G) : (G → k) →ₗ[k] k where
  toFun f := (Nat.card G : k)⁻¹ * ∑ g, f g * χ.val g⁻¹
  map_add' f h := by simp [add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c f := by simp [mul_assoc, ← Finset.mul_sum, mul_left_comm]

open Classical in
/-- Schur orthogonality for the concrete irreducible-character index type. -/
theorem coefficient_character (χ ψ : IrreducibleCharacter k G) :
    χ.coefficient ψ.val = if χ = ψ then 1 else 0 := by
  let : Invertible (Nat.card G : k) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have h := Representation.char_orthonormal ψ.representation χ.representation
  simpa only [coefficient, LinearMap.coe_mk, AddHom.coe_mk, representation_character,
    representation_equiv_iff, Nat.cast_one, Nat.cast_zero] using h

omit [Fintype G] in
/-- Distinct irreducible characters are linearly independent. -/
theorem linearIndependent [Finite G] :
    LinearIndependent k (fun χ : IrreducibleCharacter k G => χ.val) := by
  classical
  let := Fintype.ofFinite G
  rw [linearIndependent_iff']
  intro s a ha χ hχ
  have h := congrArg χ.coefficient ha
  simpa [map_sum, coefficient_character, hχ] using h

end IrreducibleCharacter

/-- There are only finitely many irreducible characters of a finite group. -/
instance [Finite G] [CharZero k] [IsAlgClosed k] : Finite (IrreducibleCharacter k G) := by
  let := Fintype.ofFinite G
  exact IrreducibleCharacter.linearIndependent.finite

noncomputable instance [Finite G] [CharZero k] [IsAlgClosed k] :
    Fintype (IrreducibleCharacter k G) := Fintype.ofFinite _

/-- Irreducible representations are determined by their characters when the group order is
nonzero in the coefficient field. -/
theorem irreducible_equiv_iff_character_eq_of_card_ne_zero [Finite G] [IsAlgClosed k]
    {V W : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup W] [Module k W] [Module.Finite k W]
    (ρ : Representation k G V) (σ : Representation k G W)
    [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ]
    (hcard : (Nat.card G : k) ≠ 0) :
    Nonempty (ρ.Equiv σ) ↔ ρ.character = σ.character := by
  constructor
  · rintro ⟨e⟩
    exact Representation.char_iso e
  · intro he
    classical
    let := Fintype.ofFinite G
    let : Invertible (Nat.card G : k) := invertibleOfNonzero hcard
    by_contra h
    have hz : (Nat.card G : k)⁻¹ * ∑ g, ρ.character g * ρ.character g⁻¹ = 0 := by
      simpa only [← he, ite_eq_right h, Nat.cast_zero] using Representation.char_orthonormal σ ρ
    have ho : (Nat.card G : k)⁻¹ * ∑ g, ρ.character g * ρ.character g⁻¹ = 1 := by
      have hr : Nonempty (ρ.Equiv ρ) := ⟨Representation.Equiv.refl ρ⟩
      simpa only [ite_eq_left hr, Nat.cast_one] using Representation.char_orthonormal ρ ρ
    exact zero_ne_one (hz.symm.trans ho)

/-- An irreducible representation is determined by its character in characteristic zero. -/
theorem irreducible_equiv_iff_character_eq [Finite G] [CharZero k] [IsAlgClosed k]
    {V W : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup W] [Module k W] [Module.Finite k W]
    (ρ : Representation k G V) (σ : Representation k G W)
    [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ] :
    Nonempty (ρ.Equiv σ) ↔ ρ.character = σ.character :=
  irreducible_equiv_iff_character_eq_of_card_ne_zero ρ σ
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

end FiniteGeneralLinear
