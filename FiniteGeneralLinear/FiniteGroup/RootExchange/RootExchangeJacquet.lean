module

public import FiniteGeneralLinear.FiniteGroup.RootExchange.RootExchange
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Root exchange on Jacquet spaces

The scalar commutation relation is deduced from the group commutator on the
common character eigenspace. Surjectivity onto the character groups implies
the nondegeneracy needed by the averaging proof.

## References

- Related Jacquet-space root exchange: Carmon2023, Theorem 6.18 and
its proof;
  CarmonZelingher2026, §3.3.2, proof of Theorem 3.19.
-/

@[expose] public section

namespace FiniteGeneralLinear

section Duality

variable {k X Y : Type*} [Field k] [CommGroup X] [CommGroup Y]

/-- The character-surjectivity hypothesis of Lemma 2.3 separates points. -/
theorem leftNondegenerate_of_surjective_reverse [Finite X]
    [HasEnoughRootsOfUnity k (Monoid.exponent X)] (c : X →* Y →* kˣ)
    (hc : Function.Surjective (reversePairing c)) : LeftNondegenerate c := by
  intro x hx
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity X k hx
  obtain ⟨y, hy⟩ := hc φ
  refine ⟨y, ?_⟩
  intro h
  apply hφ
  have he := congrArg (fun f : X →* kˣ => f x) hy
  simpa [reversePairing, h] using he.symm

/-- A pairing that realizes every character of a finite group separates points in its second
variable. -/
theorem reverse_leftNondegenerate_of_surjective [Finite Y]
    [HasEnoughRootsOfUnity k (Monoid.exponent Y)] (c : X →* Y →* kˣ)
    (hc : Function.Surjective c) : LeftNondegenerate (reversePairing c) := by
  intro y hy
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Y k hy
  obtain ⟨x, rfl⟩ := hc φ
  exact ⟨x, by simpa [reversePairing] using hφ⟩

end Duality

section Subgroups

variable {k G V : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V]
  (ρ : Representation k G V) (C X Y : Subgroup G) (χ : Character k C)
  (hX : ∀ x : X, PreservesCharacter C χ x)
  (hY : ∀ y : Y, PreservesCharacter C χ y)

/-- The commutator identity in the proof of Lemma 2.3 acts by the pairing scalar. -/
theorem jacquet_commutesUpTo (c : X →* Y →* kˣ)
    (hc : ∀ (x : X) (y : Y), ∃ z : C,
      (y : G)⁻¹ * (x : G)⁻¹ * y * x = z ∧ χ z = c x y) :
    CommutesUpTo (jacquetRepresentation ρ C X χ hX)
      (jacquetRepresentation ρ C Y χ hY) c := by
  intro x y v
  apply Subtype.ext
  change ρ y (ρ x v.val) = (c x y : k) • ρ x (ρ y v.val)
  obtain ⟨z, hz, hχ⟩ := hc x y
  have hmul : (y : G) * x = (x : G) * y * z := by rw [← hz]; group
  calc
    ρ y (ρ x v.val) = ρ ((y : G) * x) v.val := by simp
    _ = ρ ((x : G) * y * z) v.val := by rw [hmul]
    _ = (c x y : k) • ρ x (ρ y v.val) := by
      simp only [map_mul, Module.End.mul_apply, v.property z, hχ, map_smul]

/-- The common `C,χ` eigenspace with a subgroup acting trivially. -/
def jointJacquet (K : Subgroup G) : Submodule k V :=
  jacquet ρ C χ ⊓ jacquet ρ K 1

/-- Identify fixed vectors in `J_{C,χ}` with the joint Jacquet space. -/
noncomputable def jointJacquetEquiv (K : Subgroup G)
    (hK : ∀ g : K, PreservesCharacter C χ g) :
    jointJacquet ρ C χ K ≃ₗ[k]
      Representation.invariants (jacquetRepresentation ρ C K χ hK) where
  toFun v := ⟨⟨v.val, v.property.1⟩, fun g => Subtype.ext (by
    change ρ g v.val = v.val
    simpa using v.property.2 g)⟩
  invFun v := ⟨v.val.val, v.val.property, fun g => by
    have h := congrArg (fun w : jacquet ρ C χ => w.val) (v.property g)
    change ρ g v.val.val = v.val.val at h
    simpa using h⟩
  left_inv := by intro v; rfl
  right_inv := by intro v; rfl
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

/-- Lemma 2.3 on the two joint Jacquet spaces; the map is the sum over `X`. -/
noncomputable def rootExchangeJacquet [CharZero k] [Fintype X] [Fintype Y]
    (c : X →* Y →* kˣ)
    (hc : ∀ (x : X) (y : Y), ∃ z : C,
      (y : G)⁻¹ * (x : G)⁻¹ * y * x = z ∧ χ z = c x y)
    (hndX : LeftNondegenerate c) (hndY : LeftNondegenerate (reversePairing c)) :
    jointJacquet ρ C χ Y ≃ₗ[k] jointJacquet ρ C χ X :=
  (jointJacquetEquiv ρ C χ Y hY).trans
    ((rootExchange _ _ c (jacquet_commutesUpTo ρ C X Y χ hX hY c hc) hndX hndY).trans
      (jointJacquetEquiv ρ C χ X hX).symm)

/-- An extension trivial on `K` gives precisely the joint Jacquet space for `C,K`. -/
theorem jacquet_eq_jointJacquet (K B : Subgroup G) (χB : Character k B)
    (hCB : C ≤ B) (hKB : K ≤ B)
    (hB : ∀ b : B, ∃ (c : C) (g : K), (b : G) = (c : G) * g)
    (hχC : ∀ c : C, χB (Subgroup.inclusion hCB c) = χ c)
    (hχK : ∀ g : K, χB (Subgroup.inclusion hKB g) = 1) :
    jacquet ρ B χB = jointJacquet ρ C χ K := by
  ext v
  constructor
  · intro hv
    constructor
    · intro c
      simpa only [hχC, Subgroup.coe_inclusion] using hv (Subgroup.inclusion hCB c)
    · intro g
      simpa only [hχK, Units.val_one, one_smul, MonoidHom.one_apply, Subgroup.coe_inclusion]
        using hv (Subgroup.inclusion hKB g)
  · intro hv b
    obtain ⟨c, g, hb⟩ := hB b
    have hb' : b = Subgroup.inclusion hCB c * Subgroup.inclusion hKB g :=
      Subtype.ext hb
    have hvK : ρ g v = v := by simpa using hv.2 g
    rw [hb, map_mul, Module.End.mul_apply, hvK, hv.1 c, hb', map_mul, hχC, hχK, mul_one]

end Subgroups

end FiniteGeneralLinear
