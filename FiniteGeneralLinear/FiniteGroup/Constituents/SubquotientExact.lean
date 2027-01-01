module

public import FiniteGeneralLinear.FiniteGroup.Constituents.Subquotients
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Irreducible subquotients of an exact sequence

An irreducible subquotient of the middle of an exact sequence occurs in one
of the two outer representations. The proof factors an intertwiner through
the range of another when its kernel permits this. It uses no semisimplicity,
finiteness, or coefficient-characteristic assumption.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G U V W : Type*} [Field k] [Group G]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  {ρ : Representation k G U} {σ : Representation k G V} {τ : Representation k G W}

/-- A map whose kernel contains the kernel of an intertwiner factors
linearly through that intertwiner's range. -/
def factorThroughIntertwinerRangeLinear (A : ρ.IntertwiningMap σ) (B : ρ.IntertwiningMap τ)
    (hker : A.toLinearMap.ker ≤ B.toLinearMap.ker) : A.range.toSubmodule →ₗ[k] W :=
  (A.toLinearMap.ker.liftQ B.toLinearMap hker).comp A.toLinearMap.quotKerEquivRange.symm.toLinearMap

/-- The factored map takes the image of a vector to its value under the
second intertwiner. -/
theorem factorThroughIntertwinerRangeLinear_apply (A : ρ.IntertwiningMap σ)
    (B : ρ.IntertwiningMap τ) (hker : A.toLinearMap.ker ≤ B.toLinearMap.ker) (x : U) :
    factorThroughIntertwinerRangeLinear A B hker ⟨A x, ⟨x, rfl⟩⟩ = B x := by
  change (A.toLinearMap.ker.liftQ B.toLinearMap hker)
    (A.toLinearMap.quotKerEquivRange.symm ⟨A x, ⟨x, rfl⟩⟩) = B x
  have he : A.toLinearMap.quotKerEquivRange.symm
      (⟨A x, ⟨x, rfl⟩⟩ : A.range.toSubmodule) = A.toLinearMap.ker.mkQ x :=
    A.toLinearMap.quotKerEquivRange_symm_apply_image x ⟨x, rfl⟩
  exact (congrArg (A.toLinearMap.ker.liftQ B.toLinearMap hker) he).trans rfl

/-- The map factored through an intertwiner's range remains equivariant. -/
def factorThroughIntertwinerRange (A : ρ.IntertwiningMap σ) (B : ρ.IntertwiningMap τ)
    (hker : A.toLinearMap.ker ≤ B.toLinearMap.ker) :
    A.range.toRepresentation.IntertwiningMap τ where
  toLinearMap := factorThroughIntertwinerRangeLinear A B hker
  isIntertwining' g := by
    apply LinearMap.ext
    rintro ⟨y, ⟨x, rfl⟩⟩
    have hmem : σ g (A x) ∈ A.range.toSubmodule :=
      ⟨ρ g x, congrArg (fun f : U →ₗ[k] V => f x) (A.isIntertwining' g)⟩
    change factorThroughIntertwinerRangeLinear A B hker ⟨σ g (A x), hmem⟩ =
      τ g (factorThroughIntertwinerRangeLinear A B hker ⟨A x, ⟨x, rfl⟩⟩)
    have he : (⟨σ g (A x), hmem⟩ : A.range.toSubmodule) =
        ⟨A (ρ g x), ⟨ρ g x, rfl⟩⟩ := by
      apply Subtype.ext
      exact (congrArg (fun f : U →ₗ[k] V => f x) (A.isIntertwining' g)).symm
    rw [he, factorThroughIntertwinerRangeLinear_apply,
      factorThroughIntertwinerRangeLinear_apply, B.isIntertwining]

/-- Evaluation of the equivariant factorization on the image of a vector. -/
theorem factorThroughIntertwinerRange_apply (A : ρ.IntertwiningMap σ)
    (B : ρ.IntertwiningMap τ) (hker : A.toLinearMap.ker ≤ B.toLinearMap.ker) (x : U) :
    factorThroughIntertwinerRange A B hker ⟨A x, ⟨x, rfl⟩⟩ = B x :=
  factorThroughIntertwinerRangeLinear_apply A B hker x

variable {R : Type*} [AddCommGroup R] [Module k R]
  (π : Representation k G R) [Representation.IsIrreducible π]

/-- If the kernel of the second map is contained in the range of the first,
an irreducible subquotient of the middle occurs in one of the outer
representations. The maps need not be injective or surjective. -/
theorem irreducible_subquotient_of_exact
    (i : ρ.IntertwiningMap σ) (p : σ.IntertwiningMap τ)
    (hexact : p.toLinearMap.ker ≤ i.toLinearMap.range)
    (hπ : IsSubquotient π σ) : IsSubquotient π ρ ∨ IsSubquotient π τ := by
  obtain ⟨S, q, hq⟩ := hπ
  let T := subrepresentationPreimage i S
  let a := q.comp (subrepresentationPreimageMap i S)
  by_cases ha : a = 0
  · right
    let b := p.comp (subrepresentationInclusion S)
    have hker : b.toLinearMap.ker ≤ q.toLinearMap.ker := by
      intro x hx
      have hx' : p x.val = 0 := hx
      obtain ⟨y, hy⟩ := hexact hx'
      change i y = x.val at hy
      have hyS : i y ∈ S.toSubmodule := by rw [hy]; exact x.property
      let y' : T.toSubmodule := ⟨y, hyS⟩
      have he := congrArg (fun A : T.toRepresentation.IntertwiningMap π => A y') ha
      change q ⟨i y, hyS⟩ = 0 at he
      have hxy : (⟨i y, hyS⟩ : S.toSubmodule) = x := Subtype.ext hy
      rw [hxy] at he
      exact he
    let c := factorThroughIntertwinerRange b q hker
    refine ⟨b.range, c, ?_⟩
    intro z
    obtain ⟨x, hx⟩ := hq z
    refine ⟨⟨b x, ⟨x, rfl⟩⟩, ?_⟩
    change factorThroughIntertwinerRange b q hker ⟨b x, ⟨x, rfl⟩⟩ = z
    rw [factorThroughIntertwinerRange_apply, hx]
  · left
    exact ⟨T, a, (Representation.IsIrreducible.surjective_or_eq_zero a).resolve_right ha⟩

/-- The first factor embeds in a product representation. -/
def representationProdInl (ρ : Representation k G U) (σ : Representation k G V) :
    ρ.IntertwiningMap (ρ.prod σ) where
  toLinearMap := LinearMap.inl k U V
  isIntertwining' g := by
    apply LinearMap.ext
    intro v
    apply Prod.ext
    · rfl
    · change 0 = σ g 0
      exact (map_zero (σ g)).symm

/-- The second projection is equivariant for product representations. -/
def representationProdSnd (ρ : Representation k G U) (σ : Representation k G V) :
    (ρ.prod σ).IntertwiningMap σ where
  toLinearMap := LinearMap.snd k U V
  isIntertwining' g := by
    apply LinearMap.ext
    intro v
    rfl

/-- An irreducible subquotient of a product occurs in one of its factors,
without a semisimplicity assumption. -/
theorem irreducible_subquotient_prod (ρ : Representation k G U) (σ : Representation k G V)
    (h : IsSubquotient π (ρ.prod σ)) : IsSubquotient π ρ ∨ IsSubquotient π σ := by
  apply irreducible_subquotient_of_exact π
    (representationProdInl ρ σ) (representationProdSnd ρ σ) ?_ h
  intro v hv
  have hv' : v.2 = 0 := hv
  refine ⟨v.1, ?_⟩
  apply Prod.ext
  · rfl
  · exact hv'.symm

end FiniteGeneralLinear
