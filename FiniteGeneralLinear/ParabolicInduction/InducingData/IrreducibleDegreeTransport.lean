module

public import FiniteGeneralLinear.ParabolicInduction.Support.SupportPartitions

/-! # Relabeling irreducible characters along equality of degrees

These are equality transports, for example from `c*k + k` to `(c+1)*k`
in the homogeneous branching construction. They preserve the recorded
irreducible class and the actual constituent multiplicities.

## References

- Related degree reindexing for the branching calculation in
Carmon2023, §5.1, equations
  (5.1)–(5.2); the representation-theoretic induction statements are Lemmas 5.2–5.4.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F K : Type*} [Field F] [Field K] {m n : ℕ}

/-- Transport an irreducible character across an equality of general-linear degrees. -/
def irreducibleDegreeEquiv (h : m = n) :
    IrreducibleCharacter K (GeneralLinear m F) ≃ IrreducibleCharacter K (GeneralLinear n F) := by
  subst n
  exact Equiv.refl _

@[simp] theorem irreducibleDegreeEquiv_rfl
    (χ : IrreducibleCharacter K (GeneralLinear n F)) :
    irreducibleDegreeEquiv rfl χ = χ := rfl

theorem irreducibleDegreeEquiv_heq (h : m = n)
    (χ : IrreducibleCharacter K (GeneralLinear m F)) :
    HEq (irreducibleDegreeEquiv h χ) χ := by
  subst n
  rfl

@[simp] theorem irreducibleDegreeEquiv_symm_apply_apply (h : m = n)
    (χ : IrreducibleCharacter K (GeneralLinear m F)) :
    irreducibleDegreeEquiv h.symm (irreducibleDegreeEquiv h χ) = χ := by
  subst n
  rfl

theorem irreducibleDegreeEquiv_eq_iff (h : m = n)
    (χ : IrreducibleCharacter K (GeneralLinear m F))
    (η : IrreducibleCharacter K (GeneralLinear n F)) :
    irreducibleDegreeEquiv h χ = η ↔ χ = irreducibleDegreeEquiv h.symm η := by
  subst n
  rfl

theorem irreducibleDegreeEquiv_class (h : m = n)
    (χ : IrreducibleCharacter K (GeneralLinear m F)) :
    (⟨n, irreducibleDegreeEquiv h χ⟩ : GeneralLinearIrreducible F K) = ⟨m, χ⟩ := by
  subst n
  rfl

theorem irreducibleDegreeEquiv_val (h : m = n)
    (χ : IrreducibleCharacter K (GeneralLinear m F)) (g : GeneralLinear n F) :
    (irreducibleDegreeEquiv h χ).val g = χ.val (generalLinearCongr h.symm g) := by
  subst n
  rfl

theorem irreducibleDegreeEquiv_representation_character (h : m = n)
    (χ : IrreducibleCharacter K (GeneralLinear m F)) :
    (irreducibleDegreeEquiv h χ).representation.character =
      Representation.character (χ.representation.comp (generalLinearCongr h.symm).toMonoidHom) := by
  subst n
  rfl

theorem irreducibleDegreeEquiv_isCuspidal (h : m = n)
    (χ : IrreducibleCharacter K (GeneralLinear m F)) (hc : IsCuspidal χ.representation) :
    IsCuspidal (irreducibleDegreeEquiv h χ).representation := by
  subst n
  exact hc

theorem multiplicity_irreducibleDegreeEquiv (h : m = n)
    (χ : IrreducibleCharacter K (GeneralLinear m F))
    {V : Type*} [AddCommGroup V] [Module K V]
    (π : Representation K (GeneralLinear m F) V) :
    multiplicity (irreducibleDegreeEquiv h χ)
      (π.comp (generalLinearCongr h.symm).toMonoidHom) = multiplicity χ π := by
  subst n
  rfl

end FiniteGeneralLinear
