module

public import FiniteGeneralLinear.FiniteGroup.TensorFamilies.TensorFamilyIrreducibles
public import FiniteGeneralLinear.FiniteGroup.Constituents.SubrepresentationFunctors

/-!
# Selecting irreducible factors in an external tensor product
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  {r : ℕ} {G V : Fin r → Type*}
  [∀ i, Group (G i)] [∀ i, Finite (G i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, Module.Finite k (V i)]
  {W : Type*} [AddCommGroup W] [Module k W] [Module.Finite k W]

/-- A nonzero intertwiner into a tensor product selects an irreducible constituent
of each factor, with a nonzero intertwiner into their tensor product.

Reference: Carmon2023, Theorem 3.15 (irreducible constituents on the
cell Levi).
-/
theorem exists_tensor_irreducibles_of_intertwining_ne_zero
    (ρ : Representation k (∀ i, G i) W) (τ : ∀ i, Representation k (G i) (V i))
    (h : Module.finrank k (ρ.IntertwiningMap (externalTensorFamily τ)) ≠ 0) :
    ∃ χ : ∀ i, IrreducibleCharacter k (G i),
      Module.finrank k (ρ.IntertwiningMap
        (externalTensorFamily (fun i => (χ i).representation))) ≠ 0 ∧
      ∀ i, IsSubrepresentation (χ i).representation (τ i) := by
  classical
  rw [finrank_intertwining_eq_sum_multiplicities] at h
  obtain ⟨ξ, _, hξ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hleft := (mul_ne_zero_iff.mp hξ).1
  have hright := (mul_ne_zero_iff.mp hξ).2
  obtain ⟨χ, hχ⟩ := irreducible_finPi_character G ξ.representation
  let σ := externalTensorFamily (fun i => (χ i).representation)
  have hc : ξ.representation.character = σ.character := by
    funext g
    rw [hχ, externalTensorFamily_character]
    simp only [IrreducibleCharacter.representation_character]
  refine ⟨χ, ?_, ?_⟩
  · unfold multiplicity at hleft
    rw [finrank_intertwining_character_congr_left _ _ _ hc,
      finrank_intertwining_comm] at hleft
    exact hleft
  · unfold multiplicity at hright
    rw [finrank_intertwining_character_congr_left _ _ _ hc,
      finrank_externalTensorFamily_intertwining] at hright
    intro i
    have hi := Finset.prod_ne_zero_iff.mp hright i (Finset.mem_univ i)
    obtain ⟨A, hA⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k)).mp (Nat.pos_of_ne_zero hi)
    exact ⟨A, (Representation.IsIrreducible.injective_or_eq_zero A).resolve_right hA⟩

end FiniteGeneralLinear
