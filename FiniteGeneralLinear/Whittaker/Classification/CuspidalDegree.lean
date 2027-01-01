module

public import FiniteGeneralLinear.Core.GeneralLinearCardinality
public import FiniteGeneralLinear.Whittaker.Derivatives.CuspidalRestriction
public import FiniteGeneralLinear.Whittaker.Models.CharacterIndependence

/-! # The degree of a cuspidal representation

The cuspidal mirabolic restriction gives the dimension times the
unipotent order without natural-number division. The general linear
cardinality recursion then evaluates the degree quotient used in the
quadratic Hecke relation.

## References

- Carmon2023, Proposition 4.20 and proof of Theorem 5.22.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F : Type*} [Field F] [Finite F]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] {n : ℕ}

/-- The cuspidal degree times the unipotent order is the mirabolic order. -/
theorem cuspidal_degree_mul_unipotent
    (π : Representation ℂ (GeneralLinear (n + 1) F) V) [Representation.IsIrreducible π]
    (hπ : IsCuspidal π) :
    Module.finrank ℂ V * Nat.card F ^ (n + 1).choose 2 =
      Nat.card (GeneralLinear n F) * Nat.card F ^ n := by
  let ψ := chosenNontrivialAddChar F
  have hψ : ψ ≠ 0 := chosenNontrivialAddChar_ne_zero
  have hd := (cuspidalMirabolicEquiv π hπ ψ hψ).toLinearEquiv.finrank_eq
  change Module.finrank ℂ V = Module.finrank ℂ
    (InducedSpace (mirabolicUnipotent (F := F) (n := n))
      (characterRepresentation (mirabolicCharacter ψ))) at hd
  rw [finrank_induced, Module.finrank_self, mul_one] at hd
  have hc : Nat.card (mirabolicUnipotent (F := F) (n := n)) =
      Nat.card F ^ (n + 1).choose 2 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (upperUnipotent_le_mirabolic (F := F) (n := n))).toEquiv, card_upperUnipotent]
  rw [hd, ← hc, Subgroup.index_mul_card, card_mirabolic]

/-- An irreducible cuspidal representation has degree `∏ j = 1, …, n, (q^j - 1)`. -/
theorem finrank_cuspidal_product
    (π : Representation ℂ (GeneralLinear (n + 1) F) V) [Representation.IsIrreducible π]
    (hπ : IsCuspidal π) :
    Module.finrank ℂ V = ∏ i : Fin n, (Nat.card F ^ (i.val + 1) - 1) := by
  have he := cuspidal_degree_mul_unipotent π hπ
  rw [card_generalLinear_product] at he
  have hchoose : (n + 1).choose 2 = n.choose 2 + n := by
    simpa only [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ n 1
  rw [hchoose, pow_add] at he
  have hp : 0 < Nat.card F ^ n.choose 2 * Nat.card F ^ n :=
    Nat.mul_pos (pow_pos Nat.card_pos _) (pow_pos Nat.card_pos _)
  apply Nat.eq_of_mul_eq_mul_right hp
  calc
    _ = Nat.card F ^ n.choose 2 *
        (∏ i : Fin n, (Nat.card F ^ (i.val + 1) - 1)) * Nat.card F ^ n := he
    _ = _ := by ring

/-- The group order is the cuspidal degree times the explicit
Hecke coefficient. -/
theorem card_generalLinear_eq_degree_mul
    (π : Representation ℂ (GeneralLinear (n + 1) F) V) [Representation.IsIrreducible π]
    (hπ : IsCuspidal π) :
    Nat.card (GeneralLinear (n + 1) F) =
      Module.finrank ℂ V * ((Nat.card F ^ (n + 1) - 1) * Nat.card F ^ (n + 1).choose 2) := by
  rw [card_generalLinear_succ]
  have he := cuspidal_degree_mul_unipotent π hπ
  calc
    _ = (Nat.card F ^ (n + 1) - 1) *
        (Nat.card (GeneralLinear n F) * Nat.card F ^ n) := by ring
    _ = _ := by rw [← he]; ring

/-- The degree quotient in Schur averaging has Carmon’s explicit
value. -/
theorem cardinal_div_finrank_cuspidal {k : ℕ}
    (π : Representation ℂ (GeneralLinear k F) V) [Representation.IsIrreducible π]
    (hk : 0 < k) (hπ : IsCuspidal π) :
    (Nat.card (GeneralLinear k F) : ℂ) / (Module.finrank ℂ V : ℂ) =
      ((Nat.card F : ℂ) ^ k - 1) * (Nat.card F : ℂ) ^ k.choose 2 := by
  let := irreducible_nontrivial π
  have hdim : (Module.finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have hqpos : 0 < Nat.card F ^ (m + 1) := pow_pos Nat.card_pos _
  have hq : 1 ≤ Nat.card F ^ (m + 1) := by omega
  apply (div_eq_iff hdim).mpr
  rw [card_generalLinear_eq_degree_mul π hπ]
  simp only [Nat.cast_mul, Nat.cast_sub hq, Nat.cast_pow, Nat.cast_one]
  exact mul_comm (Module.finrank ℂ V : ℂ)
    (((Nat.card F : ℂ) ^ (m + 1) - 1) * (Nat.card F : ℂ) ^ (m + 1).choose 2)

end FiniteGeneralLinear.Whittaker
