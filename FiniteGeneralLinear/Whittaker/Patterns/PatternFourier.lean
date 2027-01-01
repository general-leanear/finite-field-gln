module

public import FiniteGeneralLinear.Whittaker.Patterns.PatternRoots
public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.SplitCharacterDecomposition

/-! # Character decomposition when adjoining one root

An indecomposable root is a split additive quotient of its pattern group.
Fourier decomposition on this quotient gives precisely the character
spaces obtained by assigning an arbitrary additive character to that
root. No vanishing or highest-type assertion is assumed here.

## References

- Related character extension on unipotent radicals: Carmon2023,
§4.1.1; Math738Lectures, Chapter
  6, Whittaker-vector construction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.RootPattern

variable {F V : Type*} [Field F] [Finite F] {n : ℕ}
  [AddCommGroup V] [Module ℂ V]
  (P : RootPattern n) (i j : Fin n) (hne : i ≠ j)
  (hij : P.Indecomposable i j) (hroot : P.rel i j)

/-- The elementary matrices split the additive entry quotient. -/
def rootSection : Multiplicative F →* P.subgroup (F := F) :=
  (rootHom i j hne).codRestrict _ (fun t => P.rootUnit_mem i j hne hroot t.toAdd)

@[simp] theorem entryHom_rootSection (t : Multiplicative F) :
    P.entryHom i j hne hij (P.rootSection i j hne hroot t) = t :=
  P.entryHom_rootUnit i j hne hij hroot t.toAdd

/-- The kernel of the root entry is exactly the pattern with that root removed. -/
def entryKernelEquiv : (P.entryHom (F := F) i j hne hij).ker ≃*
    (P.remove i j hij).subgroup (F := F) where
  toFun u := ⟨u.val.val, (P.mem_remove i j hij hne u.val.val).mpr
    ⟨u.val.property, congrArg Multiplicative.toAdd u.property⟩⟩
  invFun u := ⟨⟨u.val, P.remove_le i j hij u.property⟩, by
    change Multiplicative.ofAdd (u.val.val i j) = 1
    rw [((P.mem_remove i j hij hne u.val).mp u.property).2]
    rfl⟩
  left_inv u := rfl
  right_inv u := rfl
  map_mul' u v := rfl

/-- The character on the removed pattern is the restriction of the full character. -/
def removedCharacter (χ : Character ℂ (P.subgroup (F := F))) :
    Character ℂ ((P.remove i j hij).subgroup (F := F)) :=
  χ.comp (Subgroup.inclusion (P.remove_le i j hij))

/-- Identify the character space for a pattern with one root removed with the character space for
the entry homomorphism's kernel. -/
def removedCharacterSpaceEquiv (π : Representation ℂ (GeneralLinear n F) V)
    (χ : Character ℂ (P.subgroup (F := F))) :
    jacquet π (P.remove i j hij).subgroup (P.removedCharacter i j hij χ) ≃ₗ[ℂ]
      characterSpace ((π.comp P.subgroup.subtype).comp (P.entryHom i j hne hij).ker.subtype)
        (χ.comp (P.entryHom i j hne hij).ker.subtype) where
  toFun v := ⟨v.val, (mem_characterSpace _ _ _).mpr (fun u =>
    v.property (P.entryKernelEquiv i j hne hij u))⟩
  invFun v := ⟨v.val, fun u =>
    (mem_characterSpace _ _ _).mp v.property ((P.entryKernelEquiv i j hne hij).symm u)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Extend the fixed character by assigning `α` to the new root. -/
def extensionCharacter (χ : Character ℂ (P.subgroup (F := F))) (α : AddChar F ℂ) :
    Character ℂ (P.subgroup (F := F)) :=
  χ * (additiveCharacter α).comp (P.entryHom i j hne hij)

@[simp] theorem extensionCharacter_val (χ : Character ℂ (P.subgroup (F := F)))
    (α : AddChar F ℂ) (g : P.subgroup (F := F)) :
    (P.extensionCharacter i j hne hij χ α g : ℂ) =
      (χ g : ℂ) * α (g.val.val i j) := rfl

@[simp] theorem extensionCharacter_zero (χ : Character ℂ (P.subgroup (F := F))) :
    P.extensionCharacter i j hne hij χ 0 = χ := by
  apply DFunLike.ext
  intro g
  apply Units.ext
  simp only [extensionCharacter_val, AddChar.zero_apply, mul_one]

/-- The actual decomposition used in the single-root step of Theorem 6.16. -/
def rootCharacterDecomposition (π : Representation ℂ (GeneralLinear n F) V)
    (χ : Character ℂ (P.subgroup (F := F))) :
    jacquet π (P.remove i j hij).subgroup (P.removedCharacter i j hij χ) ≃ₗ[ℂ]
      (∀ α : AddChar F ℂ, jacquet π P.subgroup (P.extensionCharacter i j hne hij χ α)) := by
  let := Fintype.ofFinite F
  let e (α : AddChar F ℂ) :
      characterSpace (π.comp P.subgroup.subtype)
        (χ * (additiveCharacter α).comp (P.entryHom i j hne hij)) ≃ₗ[ℂ]
        jacquet π P.subgroup (P.extensionCharacter i j hne hij χ α) := {
    toFun v := ⟨v.val, (mem_characterSpace _ _ _).mp v.property⟩
    invFun v := ⟨v.val, (mem_characterSpace _ _ _).mpr v.property⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  let d := splitCharacterDecomposition (P.entryHom i j hne hij)
    (P.rootSection i j hne hroot) (P.entryHom_rootSection i j hne hij hroot)
    (π.comp P.subgroup.subtype) χ
  let a := P.removedCharacterSpaceEquiv i j hne hij π χ
  refine {
    toFun := fun v α => e α (d (a v) α)
    invFun := fun v => a.symm (d.symm (fun α => (e α).symm (v α)))
    left_inv := fun v => by
      change a.symm (d.symm (fun α => (e α).symm (e α (d (a v) α)))) = v
      simp only [LinearEquiv.symm_apply_apply]
    right_inv := fun v => by
      funext α
      change e α (d (a (a.symm (d.symm (fun β => (e β).symm (v β))))) α) = v α
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]
    map_add' := fun v w => by
      funext α
      simp only [map_add, Pi.add_apply]
    map_smul' := fun r v => by
      funext α
      simp only [map_smul, Pi.smul_apply, RingHom.id_apply] }

theorem rootCharacterDecomposition_symm_apply
    (π : Representation ℂ (GeneralLinear n F) V) (χ : Character ℂ (P.subgroup (F := F)))
    (v : ∀ α : AddChar F ℂ, jacquet π P.subgroup (P.extensionCharacter i j hne hij χ α)) :
    letI := Fintype.ofFinite F
    ((P.rootCharacterDecomposition i j hne hij hroot π χ).symm v).val = ∑ α, (v α).val := by
  let := Fintype.ofFinite F
  change ((splitCharacterDecomposition (P.entryHom i j hne hij)
    (P.rootSection i j hne hroot) (P.entryHom_rootSection i j hne hij hroot)
    (π.comp P.subgroup.subtype) χ).symm
      (fun α => ⟨(v α).val, (mem_characterSpace _ _ _).mpr (v α).property⟩)).val = _
  exact splitCharacterDecomposition_symm_apply _ _ _ _ _ _

include hroot in
/-- The single-root filling step reduces exactly to vanishing of all the
nontrivial extensions, as in the source.
-/
theorem jacquet_eq_removed_of_extensions_vanish
    (π : Representation ℂ (GeneralLinear n F) V) (χ : Character ℂ (P.subgroup (F := F)))
    (hvan : ∀ α : AddChar F ℂ, α ≠ 0 →
      jacquet π P.subgroup (P.extensionCharacter i j hne hij χ α) = ⊥) :
    jacquet π (P.remove i j hij).subgroup (P.removedCharacter i j hij χ) =
      jacquet π P.subgroup χ := by
  classical
  let := Fintype.ofFinite F
  let e := P.rootCharacterDecomposition i j hne hij hroot π χ
  apply le_antisymm
  · intro v hv
    let w := e ⟨v, hv⟩
    have he : v = ∑ α, (w α).val := by
      calc
        v = (e.symm w).val := (congrArg Subtype.val (e.symm_apply_apply ⟨v, hv⟩)).symm
        _ = ∑ α, (w α).val := P.rootCharacterDecomposition_symm_apply i j hne hij hroot π χ w
    have hs : (∑ α, (w α).val) = (w 0).val := by
      apply Finset.sum_eq_single 0
      · intro α _ hα
        exact (Submodule.eq_bot_iff _ |>.mp (hvan α hα)) _ (w α).property
      · simp
    rw [he, hs]
    simpa only [P.extensionCharacter_zero i j hne hij χ] using (w 0).property
  · intro v hv u
    exact hv (Subgroup.inclusion (P.remove_le i j hij) u)

include hroot in
theorem exists_nontrivial_extension_of_jacquet_ne
    (π : Representation ℂ (GeneralLinear n F) V) (χ : Character ℂ (P.subgroup (F := F)))
    (hneSpace :
      jacquet π (P.remove i j hij).subgroup (P.removedCharacter i j hij χ) ≠
        jacquet π P.subgroup χ) :
    ∃ α : AddChar F ℂ, α ≠ 0 ∧
      jacquet π P.subgroup (P.extensionCharacter i j hne hij χ α) ≠ ⊥ := by
  by_contra hn
  push Not at hn
  exact hneSpace (P.jacquet_eq_removed_of_extensions_vanish i j hne hij hroot π χ hn)

end FiniteGeneralLinear.RootPattern
