module

public import FiniteGeneralLinear.Whittaker.Classification.GenericConstituents
public import FiniteGeneralLinear.ParabolicInduction.InducingData.IrreducibleDegreeTransport

/-! # Genericity under embeddings and degree relabeling

## References

- Math738Lectures, Theorem 6.10; related construction: Carmon2023,
§4.2.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F V W : Type*} [Field F] {n : ℕ}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem isGeneric_of_isSubrepresentation
    (π : Representation ℂ (GeneralLinear n F) V)
    (σ : Representation ℂ (GeneralLinear n F) W) (ψ : AddChar F ℂ)
    (he : IsSubrepresentation π σ) (hπ : IsGeneric π ψ) : IsGeneric σ ψ := by
  obtain ⟨A, hA⟩ := he
  obtain ⟨v, hv, hvec⟩ := (isGeneric_iff_exists π ψ).mp hπ
  apply (isGeneric_iff_exists σ ψ).mpr
  refine ⟨A v, fun hz => hv (hA (hz.trans A.map_zero.symm)), ?_⟩
  intro u
  have hi := congrArg (fun T : V →ₗ[ℂ] W => T v) (A.isIntertwining' u.val)
  change A (π u.val v) = σ u.val (A v) at hi
  rw [hvec u, map_smul] at hi
  exact hi.symm

theorem isGeneric_irreducibleDegreeEquiv_iff {m : ℕ} (h : m = n)
    (χ : IrreducibleCharacter ℂ (GeneralLinear m F)) (ψ : AddChar F ℂ) :
    IsGeneric (irreducibleDegreeEquiv h χ).representation ψ ↔
      IsGeneric χ.representation ψ := by
  subst n
  rfl

end FiniteGeneralLinear.Whittaker
