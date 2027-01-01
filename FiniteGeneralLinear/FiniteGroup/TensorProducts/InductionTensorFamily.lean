module

public import FiniteGeneralLinear.FiniteGroup.Induction.CoinductionReciprocity
public import FiniteGeneralLinear.FiniteGroup.TensorFamilies.TensorFamilyIrreducibles
public import FiniteGeneralLinear.FiniteGroup.Characters.CharacterEquivalence

/-!
# Induction and external tensor products

Induction on a finite product of finite groups is the external tensor product of
the inductions. Frobenius reciprocity and factorization of intertwining dimensions
identify the multiplicities of every irreducible representation.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped TensorProduct

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

/-- Equality of every irreducible multiplicity gives an equivalence.

Reference: Carmon2023, §3.1, Propositions 3.2–3.4 (tensor products
and parabolic induction);
Theorem 3.15.
-/
theorem representation_equiv_of_multiplicities_eq
    {G V W : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup W] [Module k W] [Module.Finite k W]
    (ρ : Representation k G V) (σ : Representation k G W)
    (h : ∀ χ : IrreducibleCharacter k G, multiplicity χ ρ = multiplicity χ σ) :
    Nonempty (ρ.Equiv σ) := by
  apply (representation_equiv_iff_character_eq ρ σ).mpr
  rw [character_eq_sum_irreducibles ρ, character_eq_sum_irreducibles σ]
  apply Finset.sum_congr rfl
  intro χ _
  rw [← multiplicity, ← multiplicity, h χ]

variable {r : ℕ} {G H V : Fin r → Type*}
  [∀ i, Group (G i)] [∀ i, Finite (G i)]
  [∀ i, Group (H i)] [∀ i, Finite (H i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, Module.Finite k (V i)]

/-- Coinduction on a product group commutes with external tensor products. -/
def coindTensorFamilyEquiv (φ : ∀ i, H i →* G i)
    (π : ∀ i, Representation k (H i) (V i)) :
    (externalTensorFamily (fun i => Representation.coind (φ i) (π i))).Equiv
      (Representation.coind (MonoidHom.piMap φ) (externalTensorFamily π)) := by
  apply Classical.choice
  refine representation_equiv_of_multiplicities_eq
    (V := ⨂[k] i, Representation.coindV (φ i) (π i))
    (W := Representation.coindV (MonoidHom.piMap φ) (externalTensorFamily π))
    (externalTensorFamily (fun i => Representation.coind (φ i) (π i)))
    (Representation.coind (MonoidHom.piMap φ) (externalTensorFamily π)) ?_
  intro χ
  obtain ⟨ξ, hξ⟩ := irreducible_finPi_character G χ.representation
  let σ := externalTensorFamily (fun i => (ξ i).representation)
  have hchar : χ.representation.character = σ.character := by
    funext g
    rw [hξ, externalTensorFamily_character]
    simp only [IrreducibleCharacter.representation_character]
  unfold multiplicity
  erw [finrank_intertwining_character_congr_left
      (U := ⨂[k] i, Representation.coindV (φ i) (π i))
      (externalTensorFamily (fun i => Representation.coind (φ i) (π i)))
      χ.representation σ hchar,
    finrank_intertwining_character_congr_left
      (U := Representation.coindV (MonoidHom.piMap φ) (externalTensorFamily π))
      (Representation.coind (MonoidHom.piMap φ) (externalTensorFamily π))
      χ.representation σ hchar]
  rw [(coindHomEquiv (MonoidHom.piMap φ) σ (externalTensorFamily π)).finrank_eq]
  change Module.finrank k ((externalTensorFamily (fun i => (ξ i).representation)).IntertwiningMap
    (externalTensorFamily (fun i => Representation.coind (φ i) (π i)))) =
    Module.finrank k
      ((externalTensorFamily (fun i => (ξ i).representation.comp (φ i))).IntertwiningMap
      (externalTensorFamily π))
  rw [finrank_externalTensorFamily_intertwining, finrank_externalTensorFamily_intertwining]
  apply Finset.prod_congr rfl
  intro i _
  exact (coindHomEquiv (φ i) (ξ i).representation (π i)).finrank_eq

end FiniteGeneralLinear
