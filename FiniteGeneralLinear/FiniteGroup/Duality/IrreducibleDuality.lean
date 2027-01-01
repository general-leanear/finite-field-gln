module

public import FiniteGeneralLinear.FiniteGroup.Representations.SchurCriterion
public import FiniteGeneralLinear.FiniteGroup.Duality.DoubleDual
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Contragredience on finite-group irreducible classes

The contragredient of a finite-dimensional irreducible representation is
irreducible over any field, so duality permutes the irreducible characters.
For finite groups in characteristic zero, the character inner product also
shows that duality preserves constituent multiplicities.

## References

- Related duality of irreducibles: Carmon2023, §2.1, Theorems
2.5–2.7; Theorem 3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k M X : Type*} [Field k] [Monoid M] [AddCommGroup X] [Module k X]

/-- The coannihilator of a subrepresentation of a dual action is stable under the original
action whenever every original operator occurs in the dual action. -/
def dualActionCoannihilatorSubrepresentation (ρ : Representation k M X)
    (τ : Representation k M (Module.Dual k X)) (θ : M → M) (hθ : Function.Surjective θ)
    (hτ : ∀ m φ x, τ m φ x = φ (ρ (θ m) x)) (S : Subrepresentation τ) :
    Subrepresentation ρ where
  toSubmodule := S.toSubmodule.dualCoannihilator
  apply_mem_toSubmodule g x hx := by
    rw [Submodule.mem_dualCoannihilator] at hx ⊢
    intro φ hφ
    obtain ⟨m, hm⟩ := hθ g
    have h := hx (τ m φ) (S.apply_mem_toSubmodule m hφ)
    rw [hτ, hm] at h
    exact h

/-- A finite-dimensional irreducible representation has an irreducible dual action whenever
that action is given by the transposes of its operators along a surjective map. -/
theorem irreducible_dualAction [Module.Finite k X] (ρ : Representation k M X)
    (τ : Representation k M (Module.Dual k X)) (θ : M → M) (hθ : Function.Surjective θ)
    (hτ : ∀ m φ x, τ m φ x = φ (ρ (θ m) x)) [Representation.IsIrreducible ρ] :
    Representation.IsIrreducible τ := by
  have : Nontrivial ρ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra k M) _
  have : Nontrivial X := ρ.asModuleEquiv.injective.nontrivial
  have : Nontrivial (Module.Dual k X) := inferInstance
  have : Nontrivial (Subrepresentation τ) := ⟨⟨⊥, ⊤, by
    intro he
    have hs := congrArg Subrepresentation.toSubmodule he
    exact bot_ne_top hs⟩⟩
  refine ⟨?_⟩
  intro S
  rcases eq_bot_or_eq_top (dualActionCoannihilatorSubrepresentation ρ τ θ hθ hτ S) with hS | hS
  · right
    apply Subrepresentation.toSubmodule_injective
    have hs : S.toSubmodule.dualCoannihilator = ⊥ := congrArg Subrepresentation.toSubmodule hS
    change S.toSubmodule = ⊤
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := S.toSubmodule), hs,
      Submodule.dualAnnihilator_bot]
  · left
    apply Subrepresentation.toSubmodule_injective
    have hs : S.toSubmodule.dualCoannihilator = ⊤ := congrArg Subrepresentation.toSubmodule hS
    change S.toSubmodule = ⊥
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := S.toSubmodule), hs,
      Submodule.dualAnnihilator_top]

variable {K G V W : Type*} [Field K] [CharZero K] [Group G] [Finite G]
  [AddCommGroup V] [Module K V] [Module.Finite K V]
  [AddCommGroup W] [Module K W] [Module.Finite K W]

theorem finrank_intertwining_dual_dual (ρ : Representation K G V) (σ : Representation K G W) :
    Module.finrank K (ρ.dual.IntertwiningMap σ.dual) =
      Module.finrank K (ρ.IntertwiningMap σ) := by
  let := Fintype.ofFinite G
  let : Invertible (Nat.card G : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  apply Nat.cast_injective (R := K)
  rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank,
    ← Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
  simp only [Representation.char_dual, inv_inv]
  congr 1
  simpa only [Equiv.inv_apply, inv_inv] using
    Equiv.sum_comp (Equiv.inv G) (fun g => σ.character g * ρ.character g⁻¹)

omit [CharZero K] [Finite G] [Module.Finite K V] in
/-- The coannihilator of a subrepresentation of the contragredient is stable under the
original representation. -/
def dualCoannihilatorSubrepresentation (ρ : Representation K G V)
    (S : Subrepresentation ρ.dual) : Subrepresentation ρ :=
  dualActionCoannihilatorSubrepresentation ρ ρ.dual (fun g => g⁻¹) inv_surjective
    (fun _ _ _ => rfl) S

omit [CharZero K] [Finite G] in
/-- The dual of a finite-dimensional irreducible representation is irreducible in every
characteristic. -/
theorem dual_irreducible (ρ : Representation K G V) [Representation.IsIrreducible ρ] :
    Representation.IsIrreducible ρ.dual :=
  irreducible_dualAction ρ ρ.dual (fun g => g⁻¹) inv_surjective (fun _ _ _ => rfl)

namespace IrreducibleCharacter

omit [CharZero K] [Finite G] in
/-- The irreducible character afforded by the contragredient representation. -/
def dual (χ : IrreducibleCharacter K G) : IrreducibleCharacter K G := by
  let := dual_irreducible χ.representation
  exact ofRepresentation χ.representation.dual

omit [CharZero K] [Finite G] in
@[simp] theorem dual_val (χ : IrreducibleCharacter K G) (g : G) :
    χ.dual.val g = χ.val g⁻¹ := by
  change χ.representation.dual.character g = _
  rw [Representation.char_dual, representation_character]

omit [CharZero K] [Finite G] in
@[simp] theorem dual_dual (χ : IrreducibleCharacter K G) : χ.dual.dual = χ := by
  apply Subtype.ext
  funext g
  simp only [dual_val, inv_inv]

omit [CharZero K] [Finite G] in
/-- Contragredience as an involutive permutation of the irreducible characters. -/
def dualEquiv : Equiv.Perm (IrreducibleCharacter K G) where
  toFun := dual
  invFun := dual
  left_inv := dual_dual
  right_inv := dual_dual

omit [CharZero K] [Finite G] in
theorem dual_injective : Function.Injective (dual (K := K) (G := G)) :=
  dualEquiv.injective

variable [IsAlgClosed K]

/-- Identify the representative chosen for the dual character with the dual of the chosen
representation. -/
def dualRepresentationEquiv (χ : IrreducibleCharacter K G) :
    χ.dual.representation.Equiv χ.representation.dual :=
  Classical.choice ((representation_equiv_iff_character_eq _ _).mpr (by
    funext g
    simp only [representation_character, dual_val, Representation.char_dual]))

end IrreducibleCharacter

theorem multiplicity_dual [IsAlgClosed K] (χ : IrreducibleCharacter K G)
    (ρ : Representation K G V) : multiplicity χ.dual ρ.dual = multiplicity χ ρ := by
  unfold multiplicity
  rw [finrank_intertwining_character_congr_left _ _ _
    (Representation.char_iso (IrreducibleCharacter.dualRepresentationEquiv χ))]
  exact finrank_intertwining_dual_dual χ.representation ρ

end FiniteGeneralLinear
