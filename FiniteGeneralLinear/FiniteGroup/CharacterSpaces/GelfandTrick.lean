module

public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterSpaces
public import FiniteGeneralLinear.FiniteGroup.Mackey.MackeyAlgebra
public import FiniteGeneralLinear.FiniteGroup.Constituents.MultiplicityFree

/-! # The character version of Gelfand's anti-involution criterion

## References

- Carmon2023, §4.2, Proposition 4.18 (multiplicity at most one);
Math738Lectures, Theorem 6.2.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G : Type*} [Field k] [Group G] {H : Subgroup G}

/-- Scalar functions transforming by the same character on both sides. -/
def IsBiCharacter (χ : Character k H) (f : G → k) : Prop :=
  ∀ (a b : H) (g : G), f (a.val * g * b.val) = (χ a : k) * (χ b : k) * f g

theorem IsBiCharacter.left {χ : Character k H} {f : G → k} (hf : IsBiCharacter χ f)
    (a : H) (g : G) : f (a.val * g) = (χ a : k) * f g := by simpa using hf a 1 g

theorem IsBiCharacter.right {χ : Character k H} {f : G → k} (hf : IsBiCharacter χ f)
    (a : H) (g : G) : f (g * a.val) = (χ a : k) * f g := by simpa using hf 1 a g

/-- Nonzero values force equality of characters on every double-coset stabilizer. -/
theorem IsBiCharacter.stabilizer {χ : Character k H} {f : G → k} (hf : IsBiCharacter χ f)
    {g : G} (hg : f g ≠ 0) (a b : H) (hab : a.val * g = g * b.val) : χ a = χ b := by
  apply Units.ext
  apply mul_right_cancel₀ hg
  rw [← hf.left, ← hf.right, hab]

theorem scalarKernel_isBiCharacter (χ : Character k H)
    (T : MackeyKernel (characterRepresentation χ) (characterRepresentation χ)) :
    IsBiCharacter χ (fun g => T.val g 1) := by
  intro a b g
  have ht := congrArg (fun L : k →ₗ[k] k => L 1) (T.property a b g)
  change T.val (a.val * g * b.val) 1 = (χ a : k) * T.val g ((χ b : k) * 1) at ht
  have hs : T.val g ((χ b : k) * 1) = (χ b : k) * T.val g 1 :=
    (T.val g).map_smul (χ b : k) (1 : k)
  rw [hs, ← mul_assoc] at ht
  exact ht

theorem scalarKernel_apply (χ : Character k H)
    (T : MackeyKernel (characterRepresentation χ) (characterRepresentation χ)) (g : G) (a : k) :
    T.val g a = a * T.val g 1 := by
  simpa only [smul_eq_mul, mul_one] using (T.val g).map_smul a (1 : k)

variable [Fintype G] [Fintype H] [CharZero k]

theorem scalarKernel_convolution (χ : Character k H)
    (T S : MackeyAlgebra (characterRepresentation χ)) (g : G) :
    (MackeyAlgebra.kernel _ (T * S)).val g 1 = (Fintype.card H : k)⁻¹ •
      ∑ x : G, (MackeyAlgebra.kernel _ S).val (x⁻¹ * g) 1 *
        (MackeyAlgebra.kernel _ T).val x 1 := by
  rw [mackeyAlgebra_mul_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  exact scalarKernel_apply χ (MackeyAlgebra.kernel _ T) x _

omit [Fintype G] [Fintype H] in
/-- If an anti-involution fixes all bi-character functions, the induced
endomorphism algebra is commutative.
-/
theorem induced_end_commutative_of_anti [Finite G] (χ : Character k H) (τ : G ≃ G)
    (hτ : ∀ g h, τ (g * h) = τ h * τ g)
    (hfix : ∀ f : G → k, IsBiCharacter χ f → ∀ g, f (τ g) = f g) :
    ∀ A B : (induced H (characterRepresentation χ)).IntertwiningMap
      (induced H (characterRepresentation χ)), A * B = B * A := by
  let := Fintype.ofFinite G
  let := Fintype.ofFinite H
  have htone : τ 1 = 1 := by
    have he := hτ 1 1
    simp only [one_mul] at he
    exact (mul_eq_left).mp he.symm
  have htinv (g : G) : τ g⁻¹ = (τ g)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← hτ, mul_inv_cancel, htone]
  intro A B
  let e := mackeyAlgebraEquiv (characterRepresentation χ)
  apply e.injective
  rw [map_mul, map_mul]
  let T := e A
  let S := e B
  change T * S = S * T
  apply Subtype.ext
  funext g
  ext
  change (MackeyAlgebra.kernel _ (T * S)).val g 1 = (MackeyAlgebra.kernel _ (S * T)).val g 1
  rw [← hfix _ (scalarKernel_isBiCharacter χ (MackeyAlgebra.kernel _ (T * S))) g,
    scalarKernel_convolution, scalarKernel_convolution]
  congr 1
  calc
    (∑ x : G, (MackeyAlgebra.kernel _ S).val (x⁻¹ * τ g) 1 *
        (MackeyAlgebra.kernel _ T).val x 1) =
      ∑ x : G, (MackeyAlgebra.kernel _ S).val ((τ x)⁻¹ * τ g) 1 *
        (MackeyAlgebra.kernel _ T).val (τ x) 1 := (τ.sum_comp _).symm
    _ = ∑ x : G, (MackeyAlgebra.kernel _ S).val (g * x⁻¹) 1 *
        (MackeyAlgebra.kernel _ T).val x 1 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← htinv, ← hτ,
        hfix _ (scalarKernel_isBiCharacter χ (MackeyAlgebra.kernel _ S)),
        hfix _ (scalarKernel_isBiCharacter χ (MackeyAlgebra.kernel _ T))]
    _ = ∑ x : G, (MackeyAlgebra.kernel _ T).val (x⁻¹ * g) 1 *
        (MackeyAlgebra.kernel _ S).val x 1 := by
      rw [← Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulLeft g))
        (fun x => (MackeyAlgebra.kernel _ T).val (x⁻¹ * g) 1 *
          (MackeyAlgebra.kernel _ S).val x 1)]
      apply Finset.sum_congr rfl
      intro x _
      simp [mul_inv_rev, mul_assoc, mul_comm]

end FiniteGeneralLinear
