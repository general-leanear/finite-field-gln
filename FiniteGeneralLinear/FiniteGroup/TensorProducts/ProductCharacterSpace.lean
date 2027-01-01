module

public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterSpaces

/-! # A character space for one factor, acted on by the other

The commuting first factor acts on the second-factor character space.
Taking a further character space for the first factor is exactly the
joint product-character space. This is the blockwise character extension
used in the highest-derivative argument.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G H V : Type*} [Field k] [Group G] [Group H]
  [AddCommGroup V] [Module k V]

/-- The `χ`-eigenspace for the second factor of a product representation, as a representation of
the first factor. -/
def secondFactorCharacter (ρ : Representation k (G × H) V) (χ : Character k H) :
    Subrepresentation (ρ.comp (MonoidHom.inl G H)) where
  toSubmodule := characterSpace (ρ.comp (MonoidHom.inr G H)) χ
  apply_mem_toSubmodule g v hv := by
    apply (mem_characterSpace _ _ _).mpr
    intro h
    change ρ (1, h) (ρ (g, 1) v) = (χ h : k) • ρ (g, 1) v
    have he : ρ (1, h) (ρ (g, 1) v) = ρ (g, 1) (ρ (1, h) v) := by
      simp [← Module.End.mul_apply, ← map_mul]
    have hh := (mem_characterSpace _ _ _).mp hv h
    change ρ (1, h) v = (χ h : k) • v at hh
    rw [he, hh, map_smul]

/-- Include `K × H` in `G × H` through the subgroup inclusion on the first factor. -/
def subgroupProductInclusion (K : Subgroup G) : K × H →* G × H :=
  MonoidHom.prodMap K.subtype (MonoidHom.id H)

/-- The character of a product group obtained by multiplying characters of its two factors. -/
def productCharacter {K : Type*} [Group K] (η : Character k K) (χ : Character k H) :
    Character k (K × H) :=
  (η.comp (MonoidHom.fst K H)) * (χ.comp (MonoidHom.snd K H))

/-- Iterated character vectors and joint character vectors have the same
underlying vector, with no choice of a complementary subspace. -/
def secondFactorCharacterEquiv (ρ : Representation k (G × H) V) (χ : Character k H)
    (K : Subgroup G) (η : Character k K) :
    characterSpace ((secondFactorCharacter ρ χ).toRepresentation.comp K.subtype) η ≃ₗ[k]
      characterSpace (ρ.comp (subgroupProductInclusion K)) (productCharacter η χ) where
  toFun v := ⟨v.val.val, (mem_characterSpace _ _ _).mpr (fun gh => by
    have hh := (mem_characterSpace _ _ _).mp v.val.property gh.2
    have hg := congrArg Subtype.val ((mem_characterSpace _ _ _).mp v.property gh.1)
    change ρ (1, gh.2) v.val.val = (χ gh.2 : k) • v.val.val at hh
    change ρ (gh.1.val, 1) v.val.val = (η gh.1 : k) • v.val.val at hg
    change ρ (gh.1.val, gh.2) v.val.val = ((η gh.1 : k) * (χ gh.2 : k)) • v.val.val
    have he : ρ (gh.1.val, gh.2) v.val.val =
        ρ (gh.1.val, 1) (ρ (1, gh.2) v.val.val) := by
      simp [← Module.End.mul_apply, ← map_mul]
    rw [he, hh, map_smul, hg, smul_smul, mul_comm])⟩
  invFun v := ⟨⟨v.val, (mem_characterSpace _ _ _).mpr (fun h => by
    change ρ (1, h) v.val = (χ h : k) • v.val
    have hh := (mem_characterSpace _ _ _).mp v.property (1, h)
    change ρ (1, h) v.val = ((η 1 : k) * (χ h : k)) • v.val at hh
    simpa only [map_one, Units.val_one, one_mul] using hh)⟩,
    (mem_characterSpace _ _ _).mpr (fun g => by
      apply Subtype.ext
      change ρ (g.val, 1) v.val = (η g : k) • v.val
      have hh := (mem_characterSpace _ _ _).mp v.property (g, 1)
      change ρ (g.val, 1) v.val = ((η g : k) * (χ 1 : k)) • v.val at hh
      simpa only [map_one, Units.val_one, mul_one] using hh)⟩
  left_inv v := rfl
  right_inv v := rfl
  map_add' v w := rfl
  map_smul' a v := rfl

end FiniteGeneralLinear
