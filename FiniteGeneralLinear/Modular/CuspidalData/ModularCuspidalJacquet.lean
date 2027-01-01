module

public import FiniteGeneralLinear.Modular.CuspidalData.ModularCuspidalData
public import FiniteGeneralLinear.Modular.Jacquet.ModularParabolicAdjunction
public import FiniteGeneralLinear.FiniteGroup.TensorFamilies.TensorFamilyIrreducible

/-!
# Cuspidal inducing data and Jacquet quotients

For cuspidal inducing data over an algebraically closed field, the external
tensor product of the factors is irreducible in arbitrary characteristic.
In nondefining characteristic, a nonzero map into its parabolic induction
therefore gives a surjective map from the corresponding Jacquet module onto
that tensor product. In particular this applies to an embedding in the
cuspidal induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.ModularCuspidalData

variable {F k V : Type*} [Field F] [Finite F] [Field k] [IsAlgClosed k]
  [AddCommGroup V] [Module k V] {n : ℕ}
  (D : ModularCuspidalData F k n)

/-- A nonzero map into the cuspidal induction gives its irreducible Levi
tensor product as a quotient of the Jacquet module. -/
theorem jacquet_surjection_of_nonzero (hq : (Nat.card F : k) ≠ 0)
    (ρ : Representation k (GeneralLinear n F) V) (A : ρ.IntertwiningMap D.induced) (hA : A ≠ 0) :
    ∃ B : (D.blocks.jacquet ρ).IntertwiningMap (externalTensorFamily D.factor),
      Function.Surjective B := by
  let : Representation.IsIrreducible (externalTensorFamily D.factor) :=
    externalTensorFamily_irreducible D.factor
  let e := D.blocks.modularAdjunction hq ρ (externalTensorFamily D.factor)
  let B := e A
  have hB : B ≠ 0 := by
    intro h
    exact hA ((LinearEquiv.map_eq_zero_iff e).mp h)
  exact ⟨B, (Representation.IsIrreducible.surjective_or_eq_zero B).resolve_right hB⟩

/-- An embedding in a cuspidal induction gives the same Jacquet quotient. -/
theorem jacquet_surjection_of_embedding [Nontrivial V] (hq : (Nat.card F : k) ≠ 0)
    (ρ : Representation k (GeneralLinear n F) V) (hρ : D.Embeds ρ) :
    ∃ B : (D.blocks.jacquet ρ).IntertwiningMap (externalTensorFamily D.factor),
      Function.Surjective B := by
  obtain ⟨A, hA⟩ := hρ
  have hne : A ≠ 0 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    intro h
    apply hv
    apply hA
    simp [h]
  exact D.jacquet_surjection_of_nonzero hq ρ A hne

/-- A representation surjecting onto a nonzero representation that embeds
in the cuspidal induction has the same cuspidal Levi Jacquet quotient. -/
theorem jacquet_surjection_of_quotient {W : Type*} [AddCommGroup W] [Module k W] [Nontrivial W]
    (hq : (Nat.card F : k) ≠ 0) (ρ : Representation k (GeneralLinear n F) V)
    (τ : Representation k (GeneralLinear n F) W) (hτ : D.Embeds τ)
    (T : ρ.IntertwiningMap τ) (hT : Function.Surjective T) :
    ∃ B : (D.blocks.jacquet ρ).IntertwiningMap (externalTensorFamily D.factor),
      Function.Surjective B := by
  obtain ⟨ι, hι⟩ := hτ
  let Q := ι.comp T
  have hQ : Q ≠ 0 := by
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    obtain ⟨v, hv⟩ := hT w
    intro h
    have he := congrArg (fun R => R v) h
    change ι (T v) = 0 at he
    rw [hv] at he
    exact hw (hι (by simpa using he))
  exact D.jacquet_surjection_of_nonzero hq ρ Q hQ

end FiniteGeneralLinear.ModularCuspidalData
