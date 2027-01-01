module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.PGroup

/-!
# Cardinalities of unipotent-type groups

If a finite group is a `p`-group for the characteristic `p` of a finite
field, its cardinality is nonzero over every coefficient field in which the
finite field's cardinality is nonzero. This isolates the arithmetic input
needed for averaging over unipotent radicals in nondefining characteristic.
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {F k G : Type*} [Field F] [Finite F] [Field k] [Group G] [Finite G]

/-- The order of a finite group whose order is a power of the ground-field
characteristic is nonzero in nondefining coefficient characteristic. -/
theorem card_ne_zero_of_fieldChar_pGroup
    (hq : (Nat.card F : k) ≠ 0) (hG : IsPGroup (ringChar F) G) :
    (Nat.card G : k) ≠ 0 := by
  let p := ringChar F
  let : Fintype F := Fintype.ofFinite F
  let : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  obtain ⟨d, _, hd⟩ := FiniteField.card F p
  have hdiv : p ∣ Nat.card F := by
    rw [Nat.card_eq_fintype_card, hd]
    exact dvd_pow_self p (by exact d.ne_zero)
  have hp : (p : k) ≠ 0 := by
    intro hz
    obtain ⟨m, hm⟩ := hdiv
    apply hq
    rw [hm, Nat.cast_mul, hz, zero_mul]
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hG
  rw [hm, Nat.cast_pow]
  exact pow_ne_zero m hp

end FiniteGeneralLinear
