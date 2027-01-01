module

public import FiniteGeneralLinear.Whittaker.Characters.LeviCharacter

/-! # Whittaker vectors and parabolic induction

Evaluation on the open cell, followed by reversal inside each Levi block,
identifies the induced Whittaker space with the Levi Whittaker space.

## References

- Math738Lectures, Theorem 6.10 and Corollary 6.12; Carmon2023,
§4.2.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F V : Type*} [Field F] {n : ℕ} [AddCommGroup V] [Module ℂ V]

@[simp] theorem longConjugate_twice (g : GeneralLinear n F) :
    longWeyl * (longWeyl * g * longWeyl) * longWeyl = g := by
  calc
    _ = (longWeyl * longWeyl) * g * (longWeyl * longWeyl) := by simp only [mul_assoc]
    _ = g := by simp

/-- A stabilizer pair on the open cell comes from the opposite unipotent of the Levi. -/
theorem parabolic_openCell_pair (μ : Composition n)
    (p : parabolic (F := F) μ) (b : upperUnipotent (F := F) n)
    (he : p.val * longWeyl = longWeyl * b.val) :
    ∃ u : LeviUnipotent (F := F) μ,
      p = leviSection μ (leviLowerUnipotentHom μ u) ∧ b = leviOppositeToUnipotent μ u := by
  have hp : p.val = longWeyl * b.val * longWeyl := by
    rw [← he, mul_assoc, longWeyl_mul_self, mul_one]
  have hlow (i j : Fin n) (hij : i < j) : p.val.val i j = 0 := by
    rw [hp, longConjugate_entry]
    exact upperUnipotent_below b _ _ (Fin.rev_lt_rev.mpr hij)
  have hdiag (i : Fin n) : p.val.val i i = 1 := by
    rw [hp, longConjugate_entry, upperUnipotent_diag]
  have hlevi : p.val ∈ levi μ := by
    apply (mem_levi μ p.val).mpr
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · apply hlow
      by_contra hn
      exact (not_le_of_gt hlt) (composition_index_monotone μ (not_lt.mp hn))
    · exact p.property hgt
  let u : LeviUnipotent (F := F) μ := fun a =>
    ⟨longWeyl * leviProjection μ p a * longWeyl,
      (mem_upperUnipotent_iff _).mpr ⟨fun i j hij => by
        rw [longConjugate_entry]
        exact hlow _ _ ((μ.embedding a).strictMono (Fin.rev_lt_rev.mpr hij)),
        fun i => by
          rw [longConjugate_entry]
          exact hdiag _⟩⟩
  have hu : leviLowerUnipotentHom μ u = leviProjection μ p := by
    funext a
    exact longConjugate_twice _
  have hp' : p = leviSection μ (leviLowerUnipotentHom μ u) := by
    apply Subtype.ext
    rw [hu]
    exact (leviEmbedding_projection μ ⟨p.val, hlevi⟩).symm
  refine ⟨u, hp', Subtype.ext ?_⟩
  change b.val = longWeyl * leviEmbedding μ (leviLowerUnipotentHom μ u) * longWeyl
  rw [← show p.val = leviEmbedding μ (leviLowerUnipotentHom μ u) from
    congrArg Subtype.val hp', hp, longConjugate_twice]

theorem leviOpposite_openCell_pair (μ : Composition n) (u : LeviUnipotent (F := F) μ) :
    (leviSection μ (leviLowerUnipotentHom μ u)).val * longWeyl =
      longWeyl * (leviOppositeToUnipotent μ u).val := by
  change leviEmbedding μ _ * longWeyl = longWeyl * (longWeyl * leviEmbedding μ _ * longWeyl)
  rw [← mul_assoc longWeyl, ← mul_assoc longWeyl, longWeyl_mul_self, one_mul]

/-- The open-cell compatibility is precisely the opposite Levi character eigenspace. -/
theorem parabolic_characterCell_eq (μ : Composition n)
    (σ : Representation ℂ (LeviGroup (F := F) μ) V) (ψ : AddChar F ℂ) :
    characterCell (inflate μ σ) (character ψ) longWeyl =
      characterSpace (σ.comp (leviLowerUnipotentHom μ)) (leviCharacter μ ψ) := by
  ext v
  rw [mem_characterSpace]
  constructor
  · intro hv u
    have h := hv (leviSection μ (leviLowerUnipotentHom μ u))
      (leviOppositeToUnipotent μ u) (leviOpposite_openCell_pair μ u)
    change σ (leviProjection μ (leviSection μ (leviLowerUnipotentHom μ u))) v = _ at h
    simpa only [leviProjection_section, character_leviOpposite, MonoidHom.comp_apply] using h
  · intro hv p b he
    obtain ⟨u, rfl, rfl⟩ := parabolic_openCell_pair μ p b he
    change σ (leviProjection μ (leviSection μ (leviLowerUnipotentHom μ u))) v = _
    rw [leviProjection_section, character_leviOpposite]
    exact hv u

/-- Reversing each Levi block. -/
def leviLongWeyl (μ : Composition n) : LeviGroup (F := F) μ := fun _ => longWeyl

@[simp] theorem leviLongWeyl_mul_self (μ : Composition n) :
    leviLongWeyl (F := F) μ * leviLongWeyl μ = 1 := by funext i; exact longWeyl_mul_self

theorem leviUnipotent_longWeyl (μ : Composition n) (u : LeviUnipotent (F := F) μ) :
    leviUnipotentHom μ u * leviLongWeyl μ = leviLongWeyl μ * leviLowerUnipotentHom μ u := by
  funext i
  change (u i).val * longWeyl = longWeyl * (longWeyl * (u i).val * longWeyl)
  rw [← mul_assoc longWeyl, ← mul_assoc longWeyl, longWeyl_mul_self, one_mul]

theorem leviLowerUnipotent_longWeyl (μ : Composition n) (u : LeviUnipotent (F := F) μ) :
    leviLowerUnipotentHom μ u * leviLongWeyl μ = leviLongWeyl μ * leviUnipotentHom μ u := by
  funext i
  change (longWeyl * (u i).val * longWeyl) * longWeyl = longWeyl * (u i).val
  rw [mul_assoc, longWeyl_mul_self, mul_one]

/-- The opposite and standard Levi Whittaker spaces are explicitly isomorphic. -/
def leviWhittakerOppositeEquiv (μ : Composition n)
    (σ : Representation ℂ (LeviGroup (F := F) μ) V) (ψ : AddChar F ℂ) :
    characterSpace (σ.comp (leviLowerUnipotentHom μ)) (leviCharacter μ ψ) ≃ₗ[ℂ]
      characterSpace (σ.comp (leviUnipotentHom μ)) (leviCharacter μ ψ) where
  toFun v := ⟨σ (leviLongWeyl μ) v.val, (mem_characterSpace _ _ _).mpr (fun u => by
    change σ (leviUnipotentHom μ u) (σ (leviLongWeyl μ) v.val) = _
    rw [← Module.End.mul_apply, ← σ.map_mul, leviUnipotent_longWeyl,
      σ.map_mul, Module.End.mul_apply]
    have hv := (mem_characterSpace _ _ _).mp v.property u
    change σ (leviLowerUnipotentHom μ u) v.val = _ at hv
    rw [hv, map_smul])⟩
  invFun v := ⟨σ (leviLongWeyl μ) v.val, (mem_characterSpace _ _ _).mpr (fun u => by
    change σ (leviLowerUnipotentHom μ u) (σ (leviLongWeyl μ) v.val) = _
    rw [← Module.End.mul_apply, ← σ.map_mul, leviLowerUnipotent_longWeyl,
      σ.map_mul, Module.End.mul_apply]
    have hv := (mem_characterSpace _ _ _).mp v.property u
    change σ (leviUnipotentHom μ u) v.val = _ at hv
    rw [hv, map_smul])⟩
  left_inv v := by
    apply Subtype.ext
    change σ (leviLongWeyl μ) (σ (leviLongWeyl μ) v.val) = v.val
    rw [← Module.End.mul_apply, ← σ.map_mul, leviLongWeyl_mul_self, σ.map_one]
    rfl
  right_inv v := by
    apply Subtype.ext
    change σ (leviLongWeyl μ) (σ (leviLongWeyl μ) v.val) = v.val
    rw [← Module.End.mul_apply, ← σ.map_mul, leviLongWeyl_mul_self, σ.map_one]
    rfl
  map_add' v w := Subtype.ext (map_add _ _ _)
  map_smul' c v := Subtype.ext (map_smul _ _ _)

/-- Whittaker vectors of a parabolic induction are exactly Levi Whittaker vectors. -/
def parabolicWhittakerEquiv (μ : Composition n)
    (σ : Representation ℂ (LeviGroup (F := F) μ) V) (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) :
    vectors (parabolicInduction μ σ) ψ ≃ₗ[ℂ]
      characterSpace (σ.comp (leviUnipotentHom μ)) (leviCharacter μ ψ) :=
  (parabolicWhittakerCellEquiv μ σ ψ hψ).trans
    ((LinearEquiv.ofEq _ _ (parabolic_characterCell_eq μ σ ψ)).trans
      (leviWhittakerOppositeEquiv μ σ ψ))

/-- The standard Levi Whittaker value is evaluation at the block-reversing open cell. -/
theorem parabolicWhittakerEquiv_apply_val (μ : Composition n)
    (σ : Representation ℂ (LeviGroup (F := F) μ) V) (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (f : vectors (parabolicInduction μ σ) ψ) :
    (parabolicWhittakerEquiv μ σ ψ hψ f).val =
      f.val.val (leviEmbedding μ (leviLongWeyl μ) * longWeyl) := by
  change σ (leviLongWeyl μ) (f.val.val longWeyl) = _
  have he := f.val.property (leviSection μ (leviLongWeyl μ)) longWeyl
  change f.val.val (leviEmbedding μ (leviLongWeyl μ) * longWeyl) =
    σ (leviProjection μ (leviSection μ (leviLongWeyl μ))) (f.val.val longWeyl) at he
  simpa only [leviProjection_section] using he.symm

end FiniteGeneralLinear.Whittaker
