module

public import FiniteGeneralLinear.Whittaker.Derivatives.DerivativeDecomposition
public import FiniteGeneralLinear.Whittaker.Characters.UnipotentRecursion

/-! # Whittaker vectors and the top derivative

## References

- Math738Lectures, Theorem 6.8 and the Whittaker-model section;
Carmon2023, §6.1.2.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F V : Type*} [Field F] {n : ℕ} [AddCommGroup V] [Module ℂ V]

/-- The maximal upper unipotent group lies in the mirabolic group. -/
def unipotentToMirabolic : upperUnipotent (F := F) (n + 1) →* mirabolic (F := F) n :=
  Subgroup.inclusion upperUnipotent_le_mirabolic

/-- Whittaker vectors for a mirabolic representation. -/
abbrev mirabolicVectors (π : Representation ℂ (mirabolic (F := F) n) V)
    (ψ : AddChar F ℂ) := characterSpace (π.comp unipotentToMirabolic) (character ψ)

theorem mem_mirabolicVectors (π : Representation ℂ (mirabolic (F := F) n) V)
    (ψ : AddChar F ℂ) (v : V) :
    v ∈ mirabolicVectors π ψ ↔ ∀ u : upperUnipotent (F := F) (n + 1),
      π (unipotentToMirabolic u) v = (character ψ u : ℂ) • v :=
  mem_characterSpace _ _ _

theorem mem_phiMinusSpace_iff (ψ : AddChar F ℂ)
    (π : Representation ℂ (mirabolic (F := F) (n + 1)) V) (v : V) :
    v ∈ PhiMinusSpace ψ π ↔ ∀ x : Multiplicative (Fin (n + 1) → F),
      π (radicalEmbedding x) v = ψ (x.toAdd (Fin.last n)) • v := by
  change v ∈ Representation.invariants _ ↔ _
  rw [phiMinusSpace_eq]
  constructor
  · intro hv x
    have he := hv (radicalEquiv x)
    change π (radicalEmbedding x) v =
      (radicalCharacter ψ (radicalEquiv (Multiplicative.ofAdd x.toAdd)) : ℂ) • v at he
    simpa only [radicalCharacter_radical] using he
  · intro hv u
    obtain ⟨x, rfl⟩ := radicalEquiv.surjective u
    change π (radicalEmbedding x) v =
      (radicalCharacter ψ (radicalEquiv (Multiplicative.ofAdd x.toAdd)) : ℂ) • v
    rw [radicalCharacter_radical]
    exact hv x

theorem mirabolicVectors_le_phiMinusSpace (ψ : AddChar F ℂ)
    (π : Representation ℂ (mirabolic (F := F) (n + 1)) V) :
    mirabolicVectors π ψ ≤ PhiMinusSpace ψ π := by
  intro v hv
  apply (mem_phiMinusSpace_iff ψ π v).mpr
  intro x
  have he := (mem_mirabolicVectors π ψ v).mp hv (unipotentRadicalEmbedding x)
  rw [character_unipotentRadical] at he
  exact he

/-- Taking a character derivative preserves the full Whittaker eigenspace. -/
theorem mem_phiMinus_mirabolicVectors (ψ : AddChar F ℂ)
    (π : Representation ℂ (mirabolic (F := F) (n + 1)) V) (v : PhiMinusSpace ψ π) :
    v ∈ mirabolicVectors (phiMinus ψ π) ψ ↔ v.val ∈ mirabolicVectors π ψ := by
  rw [mem_mirabolicVectors, mem_mirabolicVectors]
  constructor
  · intro hv u
    let x := Multiplicative.ofAdd (unipotentCornerEquiv u).2
    let u₀ := unipotentCorner u
    have he : radicalEmbedding x * mirabolicSection u₀.val = unipotentToMirabolic u :=
      congrArg unipotentToMirabolic (unipotent_factor u)
    have ha : π (mirabolicSection u₀.val) v.val = (character ψ u₀ : ℂ) • v.val :=
      (phiMinus_apply ψ π (unipotentToMirabolic u₀) v).symm.trans
        (congrArg Subtype.val (hv u₀))
    have hc := congrArg (fun a => (character ψ a : ℂ)) (unipotent_factor u)
    rw [map_mul, Units.val_mul, character_unipotentRadical, character_unipotentSection] at hc
    rw [← he, π.map_mul, Module.End.mul_apply, ha, map_smul,
      (mem_phiMinusSpace_iff ψ π v.val).mp v.property x, smul_smul, mul_comm]
    exact congrArg (fun a : ℂ => a • v.val) hc
  · intro hv u
    apply Subtype.ext
    change (phiMinus ψ π (unipotentToMirabolic u) v).val = (character ψ u : ℂ) • v.val
    rw [phiMinus_apply]
    have he := hv (unipotentSection u)
    rw [character_unipotentSection] at he
    exact he

/-- Forgetting the nested subtype identifies the two Whittaker spaces. -/
def phiMinusWhittakerEquiv (ψ : AddChar F ℂ)
    (π : Representation ℂ (mirabolic (F := F) (n + 1)) V) :
    mirabolicVectors (phiMinus ψ π) ψ ≃ₗ[ℂ] mirabolicVectors π ψ where
  toFun v := ⟨v.val.val, (mem_phiMinus_mirabolicVectors ψ π v.val).mp v.property⟩
  invFun v := ⟨⟨v.val, mirabolicVectors_le_phiMinusSpace ψ π v.property⟩,
    (mem_phiMinus_mirabolicVectors ψ π _).mpr v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end FiniteGeneralLinear.Whittaker

universe u v

namespace FiniteGeneralLinear.Whittaker

variable {F : Type u} [Field F]

/-- The final derivative, a representation of the trivial group `GL₀`. -/
def topDerivative (ψ : AddChar F ℂ) : (n : ℕ) → MirabolicRep.{u, v} F n →
    Rep.{max u v} ℂ (GeneralLinear 0 F)
  | 0, π => psiMinusRep π
  | n + 1, π => topDerivative ψ n (phiMinusRep ψ π)

theorem mirabolicVectors_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (mirabolic (F := F) 0) V) (ψ : AddChar F ℂ) :
    mirabolicVectors π ψ = ⊤ := by
  apply eq_top_iff.mpr
  intro v _
  apply (mem_mirabolicVectors π ψ v).mpr
  intro u
  rw [Subsingleton.elim (unipotentToMirabolic u) 1, π.map_one, Module.End.one_apply,
    character_val, simpleRootSum_succ]
  simp

/-- The degree-one base of the top-derivative identification. -/
def psiMinusZeroWhittakerEquiv {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (mirabolic (F := F) 0) V) (ψ : AddChar F ℂ) :
    PsiMinusSpace π ≃ₗ[ℂ] mirabolicVectors π ψ :=
  (bernsteinZelevinskyBase π).symm.toLinearEquiv.trans
    ((Submodule.topEquiv : (⊤ : Submodule ℂ V) ≃ₗ[ℂ] V).symm.trans
      (LinearEquiv.ofEq _ _ (mirabolicVectors_zero π ψ).symm))

/-- The top Bernstein--Zelevinsky derivative is the
full Whittaker space. -/
def topDerivativeWhittakerEquiv (ψ : AddChar F ℂ) :
    (n : ℕ) → (π : MirabolicRep.{u, v} F n) →
      (topDerivative ψ n π).V ≃ₗ[ℂ] mirabolicVectors π.ρ ψ
  | 0, π => psiMinusZeroWhittakerEquiv π.ρ ψ
  | n + 1, π =>
      (topDerivativeWhittakerEquiv ψ n (phiMinusRep ψ π)).trans
        (phiMinusWhittakerEquiv ψ π.ρ)

end FiniteGeneralLinear.Whittaker
