module

public import FiniteGeneralLinear.FiniteGroup.Mackey.CoinductionMackeyConstituents
public import FiniteGeneralLinear.FiniteGroup.Mackey.CoinductionMackeyJacquetFixed
public import FiniteGeneralLinear.FiniteGroup.Constituents.SubquotientJacquet

/-!
# Named carriers for Jacquet Mackey pieces

A Jacquet Mackey piece is a projection range inside a kernel-fixed space
of coinduction. Giving this nested subtype a named carrier and named module
instances avoids reconstructing all three layers when concrete cuspidal
data are substituted into subquotient statements. The representation is
exactly the existing projection-range representation.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G H L V : Type*} [Field k] [Group G] [Group H] [Group L]
  [AddCommGroup V] [Module k V]
  (φ : H →* G) (Q : Subgroup G) (ψ : Q →* L) (hψ : Function.Surjective ψ)
  (τ : Representation k H V) (q : DoubleCoset.Quotient (φ.range : Set G) Q)

/-- The full kernel-fixed carrier before selecting a Mackey projection. -/
def coindJacquetModuleSpace :=
  Representation.invariants (((Representation.coind φ τ).comp Q.subtype).comp ψ.ker.subtype)

/-- Addition on the full named Jacquet carrier. -/
instance : AddCommMonoid (coindJacquetModuleSpace φ Q ψ τ) :=
  inferInstanceAs (AddCommMonoid (coindJacquetSpace φ Q ψ τ))

/-- Scalar multiplication on the full named Jacquet carrier. -/
instance : Module k (coindJacquetModuleSpace φ Q ψ τ) :=
  inferInstanceAs (Module k (coindJacquetSpace φ Q ψ τ))

/-- Additive inverses on the full named Jacquet carrier. -/
instance : AddCommGroup (coindJacquetModuleSpace φ Q ψ τ) :=
  Module.addCommMonoidToAddCommGroup k

/-- Jacquet restriction of coinduction on its named carrier. -/
def coindJacquetRepresentation : Representation k L (coindJacquetModuleSpace φ Q ψ τ) :=
  surjectiveJacquet ψ hψ ((Representation.coind φ τ).comp Q.subtype)

/-- The carrier of one Jacquet double-coset projection range. -/
def coindJacquetPieceSpace :=
  ↥(coindOrbitJacquetProjection φ Q ψ hψ τ q).range.toSubmodule

/-- Addition on the named carrier is the existing range addition. -/
instance : AddCommMonoid (coindJacquetPieceSpace φ Q ψ hψ τ q) :=
  inferInstanceAs (AddCommMonoid
    (coindOrbitJacquetProjection φ Q ψ hψ τ q).range.toSubmodule)

/-- Scalars act on the named carrier as on the existing range. -/
instance : Module k (coindJacquetPieceSpace φ Q ψ hψ τ q) :=
  inferInstanceAs (Module k
    (coindOrbitJacquetProjection φ Q ψ hψ τ q).range.toSubmodule)

/-- The module supplies additive inverses without re-inferring the
ambient coinduction and invariant-space additive groups. -/
instance : AddCommGroup (coindJacquetPieceSpace φ Q ψ hψ τ q) :=
  Module.addCommMonoidToAddCommGroup k

/-- The actual Jacquet Mackey action on its named carrier. -/
def coindJacquetPieceRepresentation : Representation k L
    (coindJacquetPieceSpace φ Q ψ hψ τ q) :=
  (coindOrbitJacquetProjection φ Q ψ hψ τ q).range.toRepresentation

variable {W : Type*} [AddCommGroup W] [Module k W]

/-- Select a Mackey piece while retaining its named carrier. -/
theorem irreducible_subquotient_coindJacquet_named_piece [Finite G]
    (δ : Representation k L W) [Representation.IsIrreducible δ]
    (hδ : IsSubquotient δ (coindJacquetRepresentation φ Q ψ hψ τ)) :
    ∃ q, IsSubquotient δ (coindJacquetPieceRepresentation φ Q ψ hψ τ q) := by
  let : AddCommGroup (coindJacquetSpace φ Q ψ τ) := Module.addCommMonoidToAddCommGroup k
  obtain ⟨r, hr⟩ := irreducible_subquotient_coindJacquet_orbit φ Q ψ hψ τ δ hδ
  exact ⟨r, hr⟩

/-- A named cell carrying a nonzero subquotient has the same actual
intersection-fixed vector as the original projection-range model. -/
theorem coindJacquetPiece_subquotient_has_mackey_fixed
    (hφ : Function.Injective φ) (δ : Representation k L W) [Nontrivial W]
    (hδ : IsSubquotient δ (coindJacquetPieceRepresentation φ Q ψ hψ τ q)) :
    ∃ v : V, v ≠ 0 ∧ v ∈ Representation.invariants
      (τ.comp (coindMackeyIntersection φ (ψ.ker.map Q.subtype) q.out).subtype) :=
  coindOrbitJacquet_subquotient_has_mackey_fixed φ hφ Q ψ hψ q τ δ hδ

variable {X : Type*} [AddCommGroup X] [Module k X]

/-- A Jacquet subquotient of a subrepresentation of coinduction occurs
in the full named Jacquet carrier. -/
theorem coindJacquet_subquotient_of_subrepresentation
    (π : Representation k G X) (δ : Representation k L W)
    (hπ : letI : AddCommGroup (Representation.coindV φ τ) :=
        Module.addCommMonoidToAddCommGroup k
      IsSubrepresentation (W := Representation.coindV φ τ) π (Representation.coind φ τ))
    (hδ : IsSubquotient δ (surjectiveJacquet ψ hψ (π.comp Q.subtype))) :
    IsSubquotient δ (coindJacquetRepresentation φ Q ψ hψ τ) := by
  let : AddCommGroup (Representation.coindV φ τ) := Module.addCommMonoidToAddCommGroup k
  exact hδ.trans ((hπ.comp Q.subtype).surjectiveJacquet ψ hψ).isSubquotient

end FiniteGeneralLinear
