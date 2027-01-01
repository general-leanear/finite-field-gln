module

public import FiniteGeneralLinear.Whittaker.Models.Bessel
public import FiniteGeneralLinear.FiniteGroup.Bessel.BesselExpansion
public import FiniteGeneralLinear.FiniteGroup.Bessel.BesselOrthogonality

/-! # Bessel orthogonality, norms, and completeness for Whittaker functions

## References

- Roditty2010, Chapter 6, §§6.1–6.2, pp. 38–56; Math738Lectures, Chapter 6, §“Bessel functions,”
  and Chapter 7, Proposition 7.21.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F V W : Type*} [Field F] [Fintype F] {n : ℕ}
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]

omit [Fintype F] in
open Classical in
theorem bessel_inv [Finite F] (π : Representation ℂ (GeneralLinear n F) V)
    (ψ : AddChar F ℂ) (g : GeneralLinear n F) :
    bessel π ψ g⁻¹ = star (bessel π ψ g) := by
  classical
  let := Fintype.ofFinite (F)
  rw [bessel_conj, bessel_dual]

omit [Fintype F] in
open Classical in
theorem bessel_eq_zero_of_not_generic [Finite F] (π : Representation ℂ (GeneralLinear n F) V)
    (ψ : AddChar F ℂ) (hπ : ¬ IsGeneric π ψ) (g : GeneralLinear n F) :
    bessel π ψ g = 0 := by
  classical
  let := Fintype.ofFinite (F)
  have hs : vectors π ψ = ⊥ := not_ne_iff.mp hπ
  have hd : Module.finrank ℂ (vectors π ψ) = 0 := by rw [hs]; simp
  let := Fintype.ofFinite (upperUnipotent (F := F) n)
  exact besselCoefficient_eq_zero_of_finrank_zero π (upperUnipotent n) (character ψ) hd g

open Classical in
/-- Orthogonality, with full group measure, also records the exact squared norm. -/
theorem bessel_orthogonality
    (π : Representation ℂ (GeneralLinear n F) V)
    (σ : Representation ℂ (GeneralLinear n F) W)
    [Representation.IsIrreducible π] [Representation.IsIrreducible σ]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) (hπ : IsGeneric π ψ) :
    (Nat.card (GeneralLinear n F) : ℂ)⁻¹ * ∑ g : GeneralLinear n F,
      bessel π ψ g * star (bessel σ ψ g) =
      if Nonempty (π.Equiv σ) then (Module.finrank ℂ V : ℂ)⁻¹ else 0 := by
  let := Fintype.ofFinite (upperUnipotent (F := F) n)
  have he := besselCoefficient_convolution π σ (upperUnipotent n) (character ψ) 1
  change (Nat.card (GeneralLinear n F) : ℂ)⁻¹ * ∑ x,
      bessel π ψ (1 * x) * bessel σ ψ x⁻¹ =
      (if Nonempty (π.Equiv σ) then (Module.finrank ℂ V : ℂ)⁻¹ else 0) *
        bessel π ψ 1 at he
  simpa only [one_mul, bessel_inv, bessel_one π ψ hψ hπ, mul_one] using he

open Classical in
/-- The Bessel expansion of a bi-Whittaker function. Nongeneric summands vanish. -/
theorem bessel_expansion (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (f : GeneralLinear n F → ℂ) (hf : IsBiCharacter (character ψ) f) (g : GeneralLinear n F) :
    f g = (Nat.card (GeneralLinear n F) : ℂ)⁻¹ *
      ∑ τ : IrreducibleCharacter ℂ (GeneralLinear n F), (τ.dimension : ℂ) *
        (∑ x : GeneralLinear n F, f x * star (bessel τ.representation ψ x)) *
          bessel τ.representation ψ g := by
  let := Fintype.ofFinite (upperUnipotent (F := F) n)
  simp_rw [← bessel_inv]
  exact biCharacter_bessel_expansion (upperUnipotent n) (character ψ)
    (fun τ => finrank_vectors_le_one τ.representation ψ hψ) f hf g

open Classical in
/-- Left Whittaker covariance suffices to reconstruct the value at the identity. -/
theorem whittaker_expansion_one (ψ : AddChar F ℂ)
    (f : GeneralLinear n F → ℂ)
    (hf : ∀ u : upperUnipotent n, ∀ g, f (u.val * g) = (character ψ u : ℂ) * f g) :
    f 1 = (Nat.card (GeneralLinear n F) : ℂ)⁻¹ *
      ∑ τ : IrreducibleCharacter ℂ (GeneralLinear n F), (τ.dimension : ℂ) *
        ∑ x : GeneralLinear n F, f x * star (bessel τ.representation ψ x) := by
  let := Fintype.ofFinite (upperUnipotent (F := F) n)
  simp_rw [← bessel_inv]
  exact leftCharacter_bessel_expansion_one (upperUnipotent n) (character ψ) f hf

open Classical in
/-- Equality of generic Bessel pairings forces equality at the identity. -/
theorem whittaker_one_eq_of_bessel_pairings (ψ : AddChar F ℂ)
    (f₁ f₂ : GeneralLinear n F → ℂ)
    (h₁ : ∀ u : upperUnipotent n, ∀ g, f₁ (u.val * g) = (character ψ u : ℂ) * f₁ g)
    (h₂ : ∀ u : upperUnipotent n, ∀ g, f₂ (u.val * g) = (character ψ u : ℂ) * f₂ g)
    (he : ∀ τ : IrreducibleCharacter ℂ (GeneralLinear n F),
      IsGeneric τ.representation ψ →
      (∑ x : GeneralLinear n F, f₁ x * star (bessel τ.representation ψ x)) =
        ∑ x : GeneralLinear n F, f₂ x * star (bessel τ.representation ψ x)) : f₁ 1 = f₂ 1 := by
  classical
  rw [whittaker_expansion_one ψ f₁ h₁, whittaker_expansion_one ψ f₂ h₂]
  congr 1
  apply Finset.sum_congr rfl
  intro τ _
  by_cases hg : IsGeneric τ.representation ψ
  · rw [he τ hg]
  · simp [bessel_eq_zero_of_not_generic τ.representation ψ hg]

open Classical in
/-- The quotient-measure inner product on Whittaker functions. -/
def whittakerPairing (f g : GeneralLinear n F → ℂ) : ℂ :=
  (Nat.card (upperUnipotent (F := F) n) : ℂ)⁻¹ *
    ∑ x : GeneralLinear n F, f x * star (g x)

open Classical in
/-- The squared Bessel norm is the unipotent index divided by the representation degree. -/
theorem bessel_norm_sq (π : Representation ℂ (GeneralLinear n F) V)
    [Representation.IsIrreducible π] (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (hπ : IsGeneric π ψ) :
    whittakerPairing (bessel π ψ) (bessel π ψ) =
      (Nat.card (GeneralLinear n F) : ℂ) /
        ((Nat.card (upperUnipotent (F := F) n) : ℂ) * (Module.finrank ℂ V : ℂ)) := by
  have he := bessel_orthogonality π π ψ hψ hπ
  rw [ite_eq_left (show Nonempty (π.Equiv π) from ⟨Representation.Equiv.refl π⟩)] at he
  have hc : (Nat.card (GeneralLinear n F) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hs : (∑ x : GeneralLinear n F, bessel π ψ x * star (bessel π ψ x)) =
      (Nat.card (GeneralLinear n F) : ℂ) * (Module.finrank ℂ V : ℂ)⁻¹ := by
    calc
      _ = (Nat.card (GeneralLinear n F) : ℂ) *
          ((Nat.card (GeneralLinear n F) : ℂ)⁻¹ *
            ∑ x : GeneralLinear n F, bessel π ψ x * star (bessel π ψ x)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
      _ = _ := by rw [he]
  rw [whittakerPairing, hs, div_eq_mul_inv, mul_inv_rev]
  ring

omit [Fintype F] in
open Classical in
/-- A generic irreducible representation is determined by its normalized Bessel function. -/
theorem equiv_of_bessel_eq [Finite F]
    (π : Representation ℂ (GeneralLinear n F) V)
    (σ : Representation ℂ (GeneralLinear n F) W)
    [Representation.IsIrreducible π] [Representation.IsIrreducible σ]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) (hπ : IsGeneric π ψ)
    (he : bessel π ψ = bessel σ ψ) : Nonempty (π.Equiv σ) := by
  classical
  let := Fintype.ofFinite (F)
  by_contra hn
  have hself := bessel_orthogonality π π ψ hψ hπ
  have hcross := bessel_orthogonality π σ ψ hψ hπ
  rw [ite_eq_left (show Nonempty (π.Equiv π) from ⟨Representation.Equiv.refl π⟩)] at hself
  rw [ite_eq_right hn, ← he, hself] at hcross
  let := irreducible_nontrivial π
  exact inv_ne_zero (Nat.cast_ne_zero.mpr Module.finrank_pos.ne') hcross

end FiniteGeneralLinear.Whittaker
