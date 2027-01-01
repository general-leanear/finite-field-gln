module

public import FiniteGeneralLinear.FiniteGroup.Mackey.CoinductionMackeyOrbits
public import FiniteGeneralLinear.FiniteGroup.Constituents.ProjectionFamilySubquotient

/-!
# Irreducible constituents of a Jacquet module on a Mackey orbit

The double-coset projections split a Jacquet representation into invariant
pieces. Every irreducible subquotient therefore occurs in one such piece,
without assuming that the representations are semisimple. This is the
constituent-level step needed when comparing cuspidal data in nondefining
characteristic.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G H L V W : Type*} [Field k] [Group G] [Finite G] [Group H] [Group L]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The kernel-fixed space underlying Jacquet restriction of coinduction. -/
abbrev coindJacquetSpace (φ : H →* G) (Q : Subgroup G) (ψ : Q →* L)
    (τ : Representation k H V) :=
  Representation.invariants (((Representation.coind φ τ).comp Q.subtype).comp ψ.ker.subtype)

/-- Every irreducible subquotient of a coinduced Jacquet representation
occurs in the range of one double-coset projection. -/
theorem irreducible_subquotient_coindJacquet_orbit (φ : H →* G) (Q : Subgroup G)
    (ψ : Q →* L) (hψ : Function.Surjective ψ) (τ : Representation k H V)
    (α : Representation k L W) [Representation.IsIrreducible α]
    (hα : letI : AddCommGroup (coindJacquetSpace φ Q ψ τ) :=
        Module.addCommMonoidToAddCommGroup k
      IsSubquotient (V := coindJacquetSpace φ Q ψ τ) α
        (surjectiveJacquet ψ hψ ((Representation.coind φ τ).comp Q.subtype))) :
    letI : AddCommGroup (coindJacquetSpace φ Q ψ τ) := Module.addCommMonoidToAddCommGroup k
    ∃ q : DoubleCoset.Quotient (φ.range : Set G) Q,
      IsSubquotient α (coindOrbitJacquetProjection φ Q ψ hψ τ q).range.toRepresentation := by
  let : AddCommGroup (coindJacquetSpace φ Q ψ τ) := Module.addCommMonoidToAddCommGroup k
  let : Finite (DoubleCoset.Quotient (φ.range : Set G) Q) :=
    Finite.of_surjective (DoubleCoset.mk φ.range Q) (fun q => ⟨q.out, DoubleCoset.out_eq' q⟩)
  let : Fintype (DoubleCoset.Quotient (φ.range : Set G) Q) := Fintype.ofFinite _
  let ρ := surjectiveJacquet ψ hψ ((Representation.coind φ τ).comp Q.subtype)
  let P := coindOrbitJacquetProjection φ Q ψ hψ τ
  apply irreducible_subquotient_of_complete_projections ρ P α ?_ ?_ ?_ hα
  · intro q f
    exact coindOrbitJacquetProjection_idempotent φ Q ψ hψ τ q f
  · intro q r hqr f
    exact coindOrbitJacquetProjection_orthogonal φ Q ψ hψ τ hqr f
  · intro f
    exact sum_coindOrbitJacquetProjection φ Q ψ hψ τ f

variable {X : Type*} [AddCommGroup X] [Module k X]

/-- If a representation embeds in coinduction and its Jacquet module
surjects onto an irreducible representation, that quotient occurs on one
double-coset Jacquet piece of the coinduction. -/
theorem coindJacquet_subquotient_of_embedding (φ : H →* G) (Q : Subgroup G)
    (ψ : Q →* L) (hψ : Function.Surjective ψ) (τ : Representation k H V)
    (ρ : Representation k G X) (α : Representation k L W) [Representation.IsIrreducible α]
    (I : ρ.IntertwiningMap (Representation.coind φ τ)) (hI : Function.Injective I)
    (T : (surjectiveJacquet ψ hψ (ρ.comp Q.subtype)).IntertwiningMap α)
    (hT : Function.Surjective T) :
    letI : AddCommGroup (coindJacquetSpace φ Q ψ τ) := Module.addCommMonoidToAddCommGroup k
    ∃ q : DoubleCoset.Quotient (φ.range : Set G) Q,
      IsSubquotient α (coindOrbitJacquetProjection φ Q ψ hψ τ q).range.toRepresentation := by
  let : AddCommGroup (Representation.coindV φ τ) := Module.addCommMonoidToAddCommGroup k
  let : AddCommGroup (coindJacquetSpace φ Q ψ τ) := Module.addCommMonoidToAddCommGroup k
  let I' : Representation.IntertwiningMap (V := X) (W := Representation.coindV φ τ)
      (ρ.comp Q.subtype) ((Representation.coind φ τ).comp Q.subtype) :=
    ⟨I.toLinearMap, fun q => I.isIntertwining' q.val⟩
  let JI := surjectiveJacquetMap ψ hψ I'
  have hJI : Function.Injective JI :=
    surjectiveJacquetMap_injective ψ hψ I' hI
  have hsub : IsSubquotient α
      (surjectiveJacquet ψ hψ ((Representation.coind φ τ).comp Q.subtype)) := by
    exact (IsSubquotient.of_surjective T hT).trans
      ((show IsSubrepresentation _ _ from ⟨JI, hJI⟩).isSubquotient)
  exact irreducible_subquotient_coindJacquet_orbit φ Q ψ hψ τ α hsub

end FiniteGeneralLinear
