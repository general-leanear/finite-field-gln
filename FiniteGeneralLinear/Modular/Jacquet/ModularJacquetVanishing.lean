module

public import FiniteGeneralLinear.FiniteGroup.Jacquet.JacquetVanishing
public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterSpaces

/-!
# Jacquet vanishing in nondefining characteristic

Averaging over a finite subgroup proves that maps to a representation
trivial on that subgroup vanish when the source has no invariant vectors,
provided only that the subgroup order is nonzero in the coefficient field.
Frobenius reciprocity gives the corresponding vanishing for an induced
character.
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Maps to a representation trivial on a subgroup vanish if the source has
no subgroup-fixed vectors and the subgroup order is nonzero in `k`. -/
theorem intertwiner_eq_zero_of_trivial_target_of_card_ne_zero
    (ρ : Representation k G V) (σ : Representation k G W) (H : Subgroup G) [Finite H]
    (hcard : (Nat.card H : k) ≠ 0) (hρ : jacquet ρ H 1 = ⊥)
    (hσ : ∀ h : H, σ h = 1) (A : ρ.IntertwiningMap σ) : A = 0 := by
  let : Fintype H := Fintype.ofFinite H
  have hfixed : Representation.invariants (ρ.comp H.subtype) = ⊥ := by
    rw [← jacquet_trivial, hρ]
  apply Representation.IntertwiningMap.ext
  ext v
  have hmean : sumAction (ρ.comp H.subtype) v = 0 := by
    have hm := sumAction_mem_invariants (ρ.comp H.subtype) v
    rw [hfixed] at hm
    exact hm
  have hcomm (h : H) : A (ρ h v) = A v := by
    rw [A.isIntertwining, hσ h]
    rfl
  have he := congrArg A hmean
  simp only [sumAction_apply, map_sum, map_zero, MonoidHom.comp_apply, Subgroup.subtype_apply,
    hcomm, Finset.sum_const, Finset.card_univ] at he
  have hc : (Fintype.card H : k) ≠ 0 := by simpa only [Nat.card_eq_fintype_card] using hcard
  rw [← Nat.cast_smul_eq_nsmul k] at he
  exact (smul_eq_zero.mp he).resolve_left hc

/-- A representation with no `N`-fixed vectors has no intertwiner into a
character induced from `H` when the character is trivial on `N` and the
order of `N` is nonzero in `k`. -/
theorem induced_character_intertwiner_eq_zero_of_jacquet
    (ρ : Representation k G V) (H : Subgroup G) (N : Subgroup H) [Finite N]
    (hcard : (Nat.card N : k) ≠ 0) (χ : Character k H)
    (hχ : ∀ n : N, χ n.val = 1) (hρ : jacquet (ρ.comp H.subtype) N 1 = ⊥)
    (A : ρ.IntertwiningMap (induced H (characterRepresentation χ))) : A = 0 := by
  let e := inductionHomEquiv ρ (characterRepresentation χ)
  apply (LinearEquiv.map_eq_zero_iff e).mp
  apply intertwiner_eq_zero_of_trivial_target_of_card_ne_zero
    (ρ.comp H.subtype) (characterRepresentation χ) N hcard hρ
  intro n
  apply LinearMap.ext
  intro a
  simp [hχ n]

end FiniteGeneralLinear
