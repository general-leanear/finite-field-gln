module

public import FiniteGeneralLinear.FiniteGroup.Constituents.Subquotients
public import FiniteGeneralLinear.FiniteGroup.Jacquet.SurjectiveJacquet

/-!
# Jacquet restriction preserves subquotient occurrence

The kernel-fixed functor sends an embedding to an embedding. If the kernel
has invertible order in the coefficient field, averaging also preserves
surjections. Applying these two facts to a subquotient presentation proves
that the actual quotient-group representation remains a subquotient after
Jacquet restriction. In particular this retains the Levi action, rather
than only the existence of a nonzero fixed vector.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k P L V W : Type*} [Field k] [Group P] [Group L]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Jacquet restriction through a surjective quotient preserves embeddings. -/
theorem IsSubrepresentation.surjectiveJacquet
    {ρ : Representation k P V} {τ : Representation k P W}
    (h : IsSubrepresentation ρ τ) (φ : P →* L) (hφ : Function.Surjective φ) :
    IsSubrepresentation (surjectiveJacquet φ hφ ρ) (surjectiveJacquet φ hφ τ) := by
  obtain ⟨A, hA⟩ := h
  exact ⟨surjectiveJacquetMap φ hφ A, surjectiveJacquetMap_injective φ hφ A hA⟩

/-- A subquotient remains a subquotient after Jacquet restriction if the
kernel order is nonzero in the coefficient field. -/
theorem IsSubquotient.surjectiveJacquet
    {ρ : Representation k P V} {τ : Representation k P W}
    (h : IsSubquotient ρ τ) (φ : P →* L) (hφ : Function.Surjective φ)
    [Fintype φ.ker] (hcard : (Fintype.card φ.ker : k) ≠ 0) :
    IsSubquotient (surjectiveJacquet φ hφ ρ) (surjectiveJacquet φ hφ τ) := by
  obtain ⟨S, A, hA⟩ := h
  have hquot : IsSubquotient (FiniteGeneralLinear.surjectiveJacquet φ hφ ρ)
      (FiniteGeneralLinear.surjectiveJacquet φ hφ S.toRepresentation) :=
    IsSubquotient.of_surjective (surjectiveJacquetMap φ hφ A)
      (surjectiveJacquetMap_surjective φ hφ hcard A hA)
  have hsub : IsSubrepresentation S.toRepresentation τ :=
    ⟨subrepresentationInclusion S, Subtype.val_injective⟩
  exact hquot.trans (hsub.surjectiveJacquet φ hφ).isSubquotient

end FiniteGeneralLinear
