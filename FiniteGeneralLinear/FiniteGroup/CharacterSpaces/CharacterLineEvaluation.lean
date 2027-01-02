module

public import FiniteGeneralLinear.FiniteGroup.Bessel.CharacterBessel

/-! # Nonvanishing of character functionals on an eigenline

A nonzero character functional cannot vanish on a nonzero vector of its
one-dimensional character space. In particular an eigenvalue on that
line is the corresponding normalized Bessel coefficient.

## References

- Related character-line evaluation: Carmon2023, §2.1, Definition
2.1 (character-isotypic Jacquet
  space) and Theorem 2.5 (Frobenius reciprocity).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V : Type*} [Field k] [CharZero k] [Group G]
  [AddCommGroup V] [Module k V]
  (ρ : Representation k G V) (H : Subgroup G) [Finite H] (χ : Character k H)

theorem characterFunctional_ne_zero_on_eigenline
    (hd : Module.finrank k (characterSpace (ρ.comp H.subtype) χ) = 1)
    (ℓ : Representation.IntertwiningMap (ρ.comp H.subtype) (characterRepresentation χ))
    (hℓ : ℓ ≠ 0) (v : V) (hv : v ∈ characterSpace (ρ.comp H.subtype) χ) (hn : v ≠ 0) :
    ℓ v ≠ 0 := by
  let v' : characterSpace (ρ.comp H.subtype) χ := ⟨v, hv⟩
  have hv' : v' ≠ 0 := fun hz => hn (congrArg Subtype.val hz)
  obtain ⟨w, hw⟩ := exists_normalized_characterVector ρ H χ ℓ hℓ
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' v' hv').mp hd w
  intro hz
  have he := congrArg (fun u : characterSpace (ρ.comp H.subtype) χ => ℓ u.val) ha
  change ℓ (a • v) = ℓ w.val at he
  rw [map_smul, hz, smul_zero, hw] at he
  exact zero_ne_one he

variable [Module.Finite k V] [Fintype H]

theorem besselCoefficient_eq_of_eigenvector
    (hd : Module.finrank k (characterSpace (ρ.comp H.subtype) χ) = 1)
    (v : V) (hv : v ∈ characterSpace (ρ.comp H.subtype) χ) (hn : v ≠ 0)
    (g : G) (a : k) (hg : ρ g v = a • v) : besselCoefficient ρ H χ g = a := by
  have hdim : Module.finrank k
      (Representation.IntertwiningMap (ρ.comp H.subtype) (characterRepresentation χ)) = 1 :=
    (finrank_characterFunctionals _ _).trans hd
  obtain ⟨ℓ, hℓ⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k)).mp
    (hdim.symm ▸ Nat.zero_lt_one)
  have hℓv := characterFunctional_ne_zero_on_eigenline ρ H χ hd ℓ hℓ v hv hn
  let m := (ℓ v)⁻¹ • ℓ
  have hm : m v = 1 := by
    change (ℓ v)⁻¹ * ℓ v = 1
    exact inv_mul_cancel₀ hℓv
  rw [besselCoefficient_eq_functional ρ H χ m ⟨v, hv⟩ hm hd g,
    hg, map_smul, hm, smul_eq_mul, mul_one]

end FiniteGeneralLinear
