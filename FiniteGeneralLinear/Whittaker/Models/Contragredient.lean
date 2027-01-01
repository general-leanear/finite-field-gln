module

public import FiniteGeneralLinear.Whittaker.Characters.Involution

/-! # The contragredient transform of Whittaker functions

## References

- Carmon2023, §4.2, Whittaker and contragredient models;
Roditty2010, §2.4, pp. 9–12;
  Math738Lectures, Chapter 6, §“Whittaker model of contragredient”; related property:
  SoudryZelingher2023, §3B2.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F : Type*} [Field F] {n : ℕ}

/-- The map `W(g) ↦ W(wₙ · (gᵀ)⁻¹)`. -/
def tilde (ψ : AddChar F ℂ) :
    InducedSpace (upperUnipotent n) (characterRepresentation (character ψ)) →ₗ[ℂ]
      InducedSpace (upperUnipotent n) (characterRepresentation (character (-ψ))) where
  toFun W := ⟨fun g => W.val (longWeyl * inverseTranspose g), by
    intro u g
    have he : longWeyl * inverseTranspose (u.val * g) =
        (unipotentInverseReflection u).val * (longWeyl * inverseTranspose g) := by
      change longWeyl * inverseTranspose (u.val * g) =
        (longWeyl * generalLinearTranspose u.val⁻¹ * longWeyl) *
          (longWeyl * inverseTranspose g)
      rw [map_mul]
      change longWeyl * (generalLinearTranspose u.val⁻¹ * inverseTranspose g) = _
      simp only [mul_assoc, ← mul_assoc longWeyl longWeyl, longWeyl_mul_self, one_mul]
    change W.val (longWeyl * inverseTranspose (u.val * g)) =
      characterRepresentation (character (-ψ)) u (W.val (longWeyl * inverseTranspose g))
    rw [he]
    have hW := W.property (unipotentInverseReflection u) (longWeyl * inverseTranspose g)
    change W.val ((unipotentInverseReflection u).val * (longWeyl * inverseTranspose g)) =
      characterRepresentation (character ψ) (unipotentInverseReflection u)
        (W.val (longWeyl * inverseTranspose g)) at hW
    rw [hW]
    simp only [characterRepresentation_apply, character_inverseReflection, character_neg,
      MonoidHom.inv_apply]⟩
  map_add' W Z := by apply Subtype.ext; rfl
  map_smul' a W := by apply Subtype.ext; rfl

@[simp]
theorem tilde_apply (ψ : AddChar F ℂ)
    (W : InducedSpace (upperUnipotent n) (characterRepresentation (character ψ)))
    (g : GeneralLinear n F) : (tilde ψ W).val g = W.val (longWeyl * inverseTranspose g) := rfl

theorem tilde_twice (ψ : AddChar F ℂ)
    (W : InducedSpace (upperUnipotent n) (characterRepresentation (character ψ)))
    (g : GeneralLinear n F) : (tilde (-ψ) (tilde ψ W)).val g = W.val g := by
  simp [tilde_apply, ← mul_assoc longWeyl longWeyl]

/-- The transform is a linear equivalence between the two full Whittaker spaces. -/
def tildeEquiv (ψ : AddChar F ℂ) :
    InducedSpace (upperUnipotent n) (characterRepresentation (character ψ)) ≃ₗ[ℂ]
      InducedSpace (upperUnipotent n) (characterRepresentation (character (-ψ))) :=
  LinearEquiv.ofBijective (tilde ψ) (by
    constructor
    · intro W Z h
      apply Subtype.ext
      funext g
      have he := congrArg (fun T => (tilde (-ψ) T).val g) h
      simpa only [tilde_twice] using he
    · intro W
      let Z := tilde (-ψ) W
      have he : character (-(-ψ)) = character (n := n) ψ := by rw [neg_neg]
      let Z' : InducedSpace (upperUnipotent n) (characterRepresentation (character ψ)) :=
        ⟨Z.val, by simpa only [he] using Z.property⟩
      refine ⟨Z', Subtype.ext ?_⟩
      funext g
      change (tilde (-ψ) W).val (longWeyl * inverseTranspose g) = W.val g
      simp [tilde_apply, ← mul_assoc longWeyl longWeyl])

/-- Right translation is intertwined with its inverse-transpose pullback. -/
theorem tilde_action (ψ : AddChar F ℂ) (g : GeneralLinear n F)
    (W : InducedSpace (upperUnipotent n) (characterRepresentation (character ψ))) :
    tilde ψ (gelfandGraev ψ (inverseTranspose g) W) =
      gelfandGraev (-ψ) g (tilde ψ W) := by
  apply Subtype.ext
  funext x
  change W.val ((longWeyl * inverseTranspose x) * inverseTranspose g) =
    W.val (longWeyl * inverseTranspose (x * g))
  rw [map_mul, mul_assoc]

/-- The equivalence is equivariant after pullback by inverse transpose. -/
def tildeRepresentationEquiv (ψ : AddChar F ℂ) :
    Representation.Equiv ((gelfandGraev (n := n) ψ).comp inverseTranspose.toMonoidHom)
      (gelfandGraev (-ψ)) :=
  Representation.Equiv.mk (tildeEquiv ψ) (fun g => LinearMap.ext (tilde_action ψ g))

end FiniteGeneralLinear.Whittaker
