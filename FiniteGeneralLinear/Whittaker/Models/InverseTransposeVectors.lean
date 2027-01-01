module

public import FiniteGeneralLinear.Whittaker.Characters.Involution

/-! # Whittaker vectors and inverse transpose

Translation by the long Weyl element identifies the Whittaker spaces of a
representation and its inverse-transpose pullback, with inverse characters.

## References

- Carmon2023, §4.2, Whittaker and contragredient models;
Roditty2010, §2.4, pp. 9–12;
  Math738Lectures, Chapter 6, §“Whittaker model of contragredient.”
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F V : Type*} [Field F] {n : ℕ} [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ (GeneralLinear n F) V) (ψ : AddChar F ℂ)

theorem inverseTranspose_mul_longWeyl (u : upperUnipotent (F := F) n) :
    inverseTranspose u.val * longWeyl =
      longWeyl * (unipotentInverseReflection u).val := by
  change inverseTranspose u.val * longWeyl =
    longWeyl * (longWeyl * inverseTranspose u.val * longWeyl)
  simp only [← mul_assoc, longWeyl_mul_self, one_mul]

/-- The forward map in the contragredient exercise. -/
def inverseTransposeVectorMap :
    vectors π ψ →ₗ[ℂ] vectors (π.comp inverseTranspose.toMonoidHom) (-ψ) where
  toFun v := ⟨π longWeyl v.val, (mem_vectors _ _ _).mpr (fun u => by
    change π (inverseTranspose u.val) (π longWeyl v.val) = _
    rw [← Module.End.mul_apply, ← map_mul, inverseTranspose_mul_longWeyl,
      map_mul, Module.End.mul_apply]
    have hv := (mem_vectors π ψ v.val).mp v.property (unipotentInverseReflection u)
    rw [hv, map_smul]
    congr 1
    change (character ψ (unipotentInverseReflection u) : ℂ) =
      (character (-ψ) u : ℂ)
    rw [character_inverseReflection, character_neg, MonoidHom.inv_apply])⟩
  map_add' v w := by apply Subtype.ext; exact map_add _ _ _
  map_smul' a v := by apply Subtype.ext; exact map_smul _ _ _

theorem inverseTransposeVectorMap_apply (v : vectors π ψ) :
    (inverseTransposeVectorMap π ψ v).val = π longWeyl v.val := rfl

/-- Inverse transpose preserves Whittaker multiplicity, reversing the character. -/
def inverseTransposeVectorsEquiv :
    vectors π ψ ≃ₗ[ℂ] vectors (π.comp inverseTranspose.toMonoidHom) (-ψ) :=
  LinearEquiv.ofBijective (inverseTransposeVectorMap π ψ) (by
    constructor
    · intro v w h
      apply Subtype.ext
      have he := congrArg (fun z => π longWeyl z.val) h
      simpa only [inverseTransposeVectorMap_apply, ← Module.End.mul_apply,
        ← map_mul, longWeyl_mul_self, map_one, Module.End.one_apply] using he
    · intro w
      let v := inverseTransposeVectorMap (π.comp inverseTranspose.toMonoidHom) (-ψ) w
      have hi : (π.comp inverseTranspose.toMonoidHom).comp
          inverseTranspose.toMonoidHom = π := by
        ext g x
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, inverseTranspose_twice]
      have hv : v.val ∈ vectors π ψ := by
        simpa only [hi, neg_neg] using v.property
      refine ⟨⟨v.val, hv⟩, ?_⟩
      apply Subtype.ext
      change π longWeyl (π (inverseTranspose longWeyl) w.val) = w.val
      simp only [inverseTranspose_longWeyl, ← Module.End.mul_apply, ← map_mul,
        longWeyl_mul_self, map_one, Module.End.one_apply])

theorem inverseTransposeVectorsEquiv_apply (v : vectors π ψ) :
    (inverseTransposeVectorsEquiv π ψ v).val = π longWeyl v.val := rfl

theorem isWhittakerType_inverseTranspose_iff :
    IsWhittakerType (π.comp inverseTranspose.toMonoidHom) (-ψ) ↔
      IsWhittakerType π ψ := by
  unfold IsWhittakerType
  rw [(inverseTransposeVectorsEquiv π ψ).finrank_eq]

end FiniteGeneralLinear.Whittaker
