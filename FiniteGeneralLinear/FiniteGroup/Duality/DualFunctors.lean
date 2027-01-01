module

public import FiniteGeneralLinear.FiniteGroup.Induction.InductionAdjunction
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.InductionTensorFamily
public import FiniteGeneralLinear.FiniteGroup.Jacquet.JacquetCharacters
public import FiniteGeneralLinear.FiniteGroup.Jacquet.CharacterJacquet
public import FiniteGeneralLinear.FiniteGroup.Induction.InductionDualPairing

/-! # Duality for induction, inflation, and Jacquet restriction

Induction duality uses the actual coset pairing and works in arbitrary
coefficient characteristic. The Jacquet equivalences below use character
identities. Twisted restriction inverts the twisting character.

## References

- Related duality under induction and Jacquet functors: Carmon2023,
§2.1, Theorems 2.5–2.7;
  Theorem 3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G H V W : Type*} [Field k] [Group G] [Group H]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Duality commutes with pullback. -/
theorem representation_dual_comp (ρ : Representation k G V) (φ : H →* G) :
    Representation.dual (ρ.comp φ) = ρ.dual.comp φ := by
  ext g f v
  change f (ρ (φ g⁻¹) v) = f (ρ (φ g)⁻¹ v)
  rw [map_inv]

/-- Duality inverts a one-dimensional twist. -/
theorem characterTwist_dual (ρ : Representation k G V) (χ : Character k G) :
    (characterTwist ρ χ).dual = characterTwist ρ.dual χ⁻¹ := by
  ext g f v
  change f ((χ g⁻¹ : k) • ρ g⁻¹ v) = (χ⁻¹ g : k) • f (ρ g⁻¹ v)
  rw [map_smul]
  simp only [map_inv, MonoidHom.inv_apply]

variable [CharZero k] [Module.Finite k V] [Module.Finite k W]

/-- Transposing a bilinear intertwiner exchanges its two arguments. -/
theorem finrank_intertwining_dual_swap [Finite G]
    (ρ : Representation k G V) (σ : Representation k G W) :
    Module.finrank k (ρ.IntertwiningMap σ.dual) =
      Module.finrank k (σ.IntertwiningMap ρ.dual) := by
  let := Fintype.ofFinite G
  let : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  apply Nat.cast_injective (R := k)
  rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank,
    ← Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
  simp only [Representation.char_dual, mul_comm]

omit [CharZero k] in
/-- Finite-group induction commutes with contragredience over any field,
by the nondegenerate coset pairing. -/
def inducedDualEquiv [Finite G] (K : Subgroup G)
    (ρ : Representation k K V) : (induced K ρ).dual.Equiv (induced K ρ.dual) := by
  let : Fintype (RightCosets K) := Fintype.ofFinite _
  exact (inducedDualCosetEquiv K ρ).symm

variable {P L : Type*} [Group P] [Group L]

/-- Averaging and inversion give the character identity for dual Jacquet modules. -/
theorem splitJacquet_dual_character (p : P →* L) (s : L →* P) [Finite p.ker]
    (ρ : Representation k P V) (l : L) :
    (Representation.dual (splitJacquet p s ρ)).character l =
      Representation.character (V := Representation.invariants (ρ.dual.comp p.ker.subtype))
        (splitJacquet p s ρ.dual) l := by
  let := Fintype.ofFinite p.ker
  rw [Representation.char_dual, splitJacquet_character, splitJacquet_character]
  simp only [Representation.char_dual, map_inv, mul_inv_rev]
  congr 1
  rw [← Equiv.sum_comp (Equiv.inv p.ker)]
  apply Finset.sum_congr rfl
  intro u _
  change ρ.character ((s l)⁻¹ * (u.val)⁻¹) = ρ.character (u.val⁻¹ * (s l)⁻¹)
  exact Representation.char_mul_comm ρ _ _

/-- Duality commutes with kernel invariants and the quotient action. -/
def splitJacquetDualEquiv [Finite L] (p : P →* L) (s : L →* P) [Finite p.ker]
    (ρ : Representation k P V) :
    Representation.Equiv (Representation.dual (splitJacquet p s ρ))
      (splitJacquet p s ρ.dual) := by
  let := Fintype.ofFinite p.ker
  exact Classical.choice ((representation_equiv_iff_character_eq
    (V := Module.Dual k (Representation.invariants (ρ.comp p.ker.subtype)))
    (W := Representation.invariants (ρ.dual.comp p.ker.subtype))
    (Representation.dual (splitJacquet p s ρ)) (splitJacquet p s ρ.dual)).mpr
    (funext (splitJacquet_dual_character p s ρ)))

/-- Twisted Jacquet restriction commutes with duality after inverting the character. -/
def twistedSplitJacquetDualEquiv [Finite L] (p : P →* L) (s : L →* P) [Finite p.ker]
    (χ : Character k P) (ρ : Representation k P V) :
    Representation.Equiv (Representation.dual (twistedSplitJacquet p s χ ρ))
      (twistedSplitJacquet p s χ⁻¹ ρ.dual) := by
  apply Classical.choice
  apply (representation_equiv_iff_character_eq
    (V := Module.Dual k
      (Representation.invariants ((characterTwist ρ χ⁻¹).comp p.ker.subtype)))
    (W := Representation.invariants
      ((characterTwist ρ.dual (χ⁻¹)⁻¹).comp p.ker.subtype))
    (Representation.dual (twistedSplitJacquet p s χ ρ))
    (twistedSplitJacquet p s χ⁻¹ ρ.dual)).mpr
  funext l
  exact (splitJacquet_dual_character p s (characterTwist ρ χ⁻¹) l).trans
    (congrArg (fun τ : Representation k P (Module.Dual k V) =>
      Representation.character (splitJacquet p s τ) l) (characterTwist_dual ρ χ⁻¹))

end FiniteGeneralLinear
