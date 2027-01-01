module

public import FiniteGeneralLinear.FiniteGroup.Jacquet.SplitJacquet
public import FiniteGeneralLinear.FiniteGroup.Fourier.AbelianFourier

/-! # Decomposing a character space along a split abelian quotient

After twisting by an extending character, the kernel character space is
the space of kernel-fixed vectors. Its quotient-character spaces are
exactly the character spaces for the corresponding extensions. This is
the character decomposition used when filling roots in Carmon's
Theorem 6.16.

## References

- Related decomposition by character eigenspaces: Carmon2023, §2.1,
Definition 2.1
  (character-isotypic Jacquet space); Math738Lectures, Chapter 2, “Harmonic analysis for finite
  groups.”
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k P L V : Type*} [Field k] [Group P] [Group L]
  [AddCommGroup V] [Module k V]
  (p : P →* L) (s : L →* P) (hs : ∀ l, p (s l) = l)
  (ρ : Representation k P V) (χ : Character k P)

/-- Twisting removes the prescribed kernel character. -/
def splitCharacterKernelEquiv :
    characterSpace (ρ.comp p.ker.subtype) (χ.comp p.ker.subtype) ≃ₗ[k]
      Representation.invariants ((characterTwist ρ χ⁻¹).comp p.ker.subtype) :=
  LinearEquiv.refl k _

/-- Taking a quotient-character space extends the prescribed kernel character.
The equivalence leaves the underlying vector unchanged. -/
def splitCharacterSpaceEquiv (ω : Character k L) :
    characterSpace (splitJacquet p s (characterTwist ρ χ⁻¹)) ω ≃ₗ[k]
      characterSpace ρ (χ * ω.comp p) where
  toFun v := ⟨v.val.val, (mem_characterSpace _ _ _).mpr (fun g => by
    have he := splitJacquet_action p s hs (characterTwist ρ χ⁻¹) g v.val
    have hv := congrArg Subtype.val ((mem_characterSpace _ _ _).mp v.property (p g))
    simp only [characterTwist_apply, MonoidHom.inv_apply,
      Units.val_inv_eq_inv_val] at he
    change ((splitJacquet p s (characterTwist ρ χ⁻¹)) (p g) v.val).val =
      (ω (p g) : k) • v.val.val at hv
    have hh := congrArg (fun w : V => (χ g : k) • w) (he.trans hv)
    change ρ g v.val.val = ((χ g : k) * (ω (p g) : k)) • v.val.val
    simpa only [smul_smul, mul_inv_cancel₀ (χ g).ne_zero, one_smul] using hh)⟩
  invFun v := ⟨⟨v.val, fun u => by
    have hv := (mem_characterSpace _ _ _).mp v.property u.val
    change ρ u.val v.val = ((χ u.val : k) * (ω (p u.val) : k)) • v.val at hv
    change (χ⁻¹ u.val : k) • ρ u.val v.val = v.val
    simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
    rw [hv, u.property, map_one, Units.val_one, mul_one, smul_smul,
      inv_mul_cancel₀ (χ u.val).ne_zero, one_smul]⟩,
    (mem_characterSpace _ _ _).mpr (fun l => by
      apply Subtype.ext
      have hv := (mem_characterSpace _ _ _).mp v.property (s l)
      change ρ (s l) v.val = ((χ (s l) : k) * (ω (p (s l)) : k)) • v.val at hv
      change (χ⁻¹ (s l) : k) • ρ (s l) v.val = (ω l : k) • v.val
      simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
      rw [hv, hs, smul_smul, ← mul_assoc, inv_mul_cancel₀ (χ (s l)).ne_zero, one_mul])⟩
  left_inv v := rfl
  right_inv v := rfl
  map_add' v w := rfl
  map_smul' a v := rfl

@[simp] theorem splitCharacterSpaceEquiv_apply (ω : Character k L)
    (v : characterSpace (splitJacquet p s (characterTwist ρ χ⁻¹)) ω) :
    (splitCharacterSpaceEquiv p s hs ρ χ ω v).val = v.val.val := rfl

variable {A : Type*} [AddCommGroup A] [Fintype A] [Module ℂ V]

/-- The full character decomposition along a split finite abelian quotient. -/
def splitCharacterDecomposition
    (p : P →* Multiplicative A) (s : Multiplicative A →* P)
    (hs : ∀ a, p (s a) = a) (ρ : Representation ℂ P V) (χ : Character ℂ P) :
    characterSpace (ρ.comp p.ker.subtype) (χ.comp p.ker.subtype) ≃ₗ[ℂ]
      (∀ α : AddChar A ℂ, characterSpace ρ (χ * (additiveCharacter α).comp p)) :=
  (splitCharacterKernelEquiv p ρ χ).trans
    ((characterDecompositionEquiv (splitJacquet p s (characterTwist ρ χ⁻¹))).trans
      (LinearEquiv.piCongrRight (fun α =>
        splitCharacterSpaceEquiv p s hs ρ χ (additiveCharacter α))))

@[simp] theorem splitCharacterDecomposition_symm_apply
    (p : P →* Multiplicative A) (s : Multiplicative A →* P)
    (hs : ∀ a, p (s a) = a) (ρ : Representation ℂ P V) (χ : Character ℂ P)
    (v : ∀ α : AddChar A ℂ, characterSpace ρ (χ * (additiveCharacter α).comp p)) :
    (splitCharacterDecomposition p s hs ρ χ |>.symm v).val = ∑ α, (v α).val := by
  change (∑ α, ((splitCharacterSpaceEquiv p s hs ρ χ
      (additiveCharacter α)).symm (v α)).val).val = _
  rw [Submodule.coe_sum]
  rfl

end FiniteGeneralLinear
