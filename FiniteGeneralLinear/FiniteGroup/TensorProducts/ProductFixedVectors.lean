module

public import FiniteGeneralLinear.FiniteGroup.Constituents.Constituents
public import FiniteGeneralLinear.FiniteGroup.Constituents.SubrepresentationFunctors

/-!
# Fixed vectors for one factor of a product

A nonzero vector fixed by the second factor yields an irreducible first-factor
quotient on which the second factor acts trivially.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G H V : Type*} [Field k] [Group G] [Group H]
  [AddCommGroup V] [Module k V]

/-- The second-factor fixed space, as a representation of the first factor. -/
def secondFactorFixed (ρ : Representation k (G × H) V) :
    Subrepresentation (ρ.comp (MonoidHom.inl G H)) where
  toSubmodule := Representation.invariants (ρ.comp (MonoidHom.inr G H))
  apply_mem_toSubmodule g v hv := by
    intro h
    change ρ (1, h) (ρ (g, 1) v) = ρ (g, 1) v
    have he : ρ (1, h) (ρ (g, 1) v) = ρ (g, 1) (ρ (1, h) v) := by
      simp [← Module.End.mul_apply, ← map_mul]
    exact he.trans (congrArg (ρ (g, 1)) (hv h))

/-- The fixed space embeds equivariantly after inflation from the first factor. -/
def secondFactorFixedInclusion (ρ : Representation k (G × H) V) :
    Representation.IntertwiningMap
      ((secondFactorFixed ρ).toRepresentation.comp (MonoidHom.fst G H)) ρ where
  toLinearMap := (secondFactorFixed ρ).toSubmodule.subtype
  isIntertwining' gh := by
    ext v
    change ρ (gh.1, 1) v.val = ρ gh v.val
    have hv := v.property gh.2
    change ρ (1, gh.2) v.val = v.val at hv
    calc
      ρ (gh.1, 1) v.val = ρ (gh.1, 1) (ρ (1, gh.2) v.val) := by rw [hv]
      _ = ρ gh v.val := by simp [← Module.End.mul_apply, ← map_mul]

variable [Finite G] [Finite H] [CharZero k]

/-- A nonzero second-factor fixed space supplies an irreducible first-factor quotient.

Reference: Related product-group invariants: Carmon2023, §2.1,
Theorem 2.5; Theorem 3.15.
-/
theorem exists_first_factor_quotient (ρ : Representation k (G × H) V)
    (v : V) (hv : v ≠ 0) (hfix : ∀ h, ρ (1, h) v = v) :
    ∃ S : Subrepresentation (secondFactorFixed ρ).toRepresentation,
      Representation.IsIrreducible S.toRepresentation ∧
      ∃ A : ρ.IntertwiningMap (S.toRepresentation.comp (MonoidHom.fst G H)), A ≠ 0 := by
  let w : (secondFactorFixed ρ).toSubmodule := ⟨v, hfix⟩
  have hw : w ≠ 0 := fun h => hv (congrArg Subtype.val h)
  let : Nontrivial (secondFactorFixed ρ).toSubmodule := ⟨⟨w, 0, hw⟩⟩
  obtain ⟨S, hS⟩ := exists_irreducible_subrepresentation (secondFactorFixed ρ).toRepresentation
  let := hS
  let := irreducible_nontrivial S.toRepresentation
  let j₀ : Representation.IntertwiningMap
      (S.toRepresentation.comp (MonoidHom.fst G H))
      ((secondFactorFixed ρ).toRepresentation.comp (MonoidHom.fst G H)) :=
    ⟨(subrepresentationInclusion S).toLinearMap,
      fun g => (subrepresentationInclusion S).isIntertwining' g.1⟩
  let j := (secondFactorFixedInclusion ρ).comp j₀
  have hj : Function.Injective j := by
    intro x y h
    exact Subtype.ext (Subtype.ext h)
  obtain ⟨A, hA⟩ := exists_intertwining_retraction _ ρ j hj
  refine ⟨S, hS, A, ?_⟩
  intro hz
  obtain ⟨x, hx⟩ := exists_ne (0 : S.toSubmodule)
  have he := congrArg (fun B :
    Representation.IntertwiningMap (S.toRepresentation.comp (MonoidHom.fst G H))
      (S.toRepresentation.comp (MonoidHom.fst G H)) => B x) hA
  have he' : (0 : S.toSubmodule) = x := by simpa [hz] using he
  exact hx he'.symm

end FiniteGeneralLinear
