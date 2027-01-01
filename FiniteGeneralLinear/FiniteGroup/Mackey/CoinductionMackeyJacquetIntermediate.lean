module

public import FiniteGeneralLinear.FiniteGroup.Mackey.CoinductionMackeyJacquetInduction
public import FiniteGeneralLinear.FiniteGroup.Induction.InductionSubgroupStages

/-!
# Jacquet Mackey pieces induced through a larger subgroup

If the image of a double-coset intersection lies in a subgroup of the Levi
quotient, induction in stages identifies the corresponding Jacquet piece with
induction from that intermediate subgroup. The resulting subquotient
statement is valid in arbitrary characteristic and does not assume
semisimplicity or a splitting of the quotient.
-/

@[expose] public section

noncomputable section
namespace FiniteGeneralLinear

variable {k G H L V : Type*} [Field k] [Group G] [Group H] [Group L]
  [AddCommGroup V] [Module k V]

/-- The representation induced from the intersection image to an intermediate
subgroup of the Levi quotient. -/
def coindOrbitIntermediateRepresentation (φ : H →* G) (hφ : Function.Injective φ)
    (Q : Subgroup G) (ψ : Q →* L)
    (q : DoubleCoset.Quotient (φ.range : Set G) Q) (τ : Representation k H V)
    (P : Subgroup L) (h : coindOrbitLeviImage φ Q ψ q.out ≤ P) :
    let S := coindOrbitLeviImage φ Q ψ q.out
    let δ := coindOrbitLeviInducingRepresentation φ hφ Q ψ q.out τ
    Representation k P (InducedSpace (S.subgroupOf P)
      (δ.comp (Subgroup.subgroupOfEquivOfLe h).toMonoidHom)) :=
  induced ((coindOrbitLeviImage φ Q ψ q.out).subgroupOf P)
    ((coindOrbitLeviInducingRepresentation φ hφ Q ψ q.out τ).comp
      (Subgroup.subgroupOfEquivOfLe h).toMonoidHom)

/-- A Jacquet Mackey piece may be induced through any subgroup containing its Levi image. -/
def coindOrbitJacquetIntermediateInductionEquiv (φ : H →* G) (hφ : Function.Injective φ)
    (Q : Subgroup G) (ψ : Q →* L) (hψ : Function.Surjective ψ)
    (q : DoubleCoset.Quotient (φ.range : Set G) Q) (τ : Representation k H V)
    (P : Subgroup L) (h : coindOrbitLeviImage φ Q ψ q.out ≤ P) :
    letI : AddCommGroup (Representation.coindV φ τ) := Module.addCommMonoidToAddCommGroup k
    let J := coindOrbitJacquetProjection φ Q ψ hψ τ q
    let S := coindOrbitLeviImage φ Q ψ q.out
    let δ := coindOrbitLeviInducingRepresentation φ hφ Q ψ q.out τ
    J.range.toRepresentation.Equiv
      (induced P (induced (S.subgroupOf P)
        (δ.comp (Subgroup.subgroupOfEquivOfLe h).toMonoidHom))) := by
  let : AddCommGroup (Representation.coindV φ τ) := Module.addCommMonoidToAddCommGroup k
  exact (coindOrbitJacquetInductionEquivOfCoset φ hφ Q ψ hψ q τ).trans
    (subgroupInductionStages (coindOrbitLeviImage φ Q ψ q.out) P h
      (coindOrbitLeviInducingRepresentation φ hφ Q ψ q.out τ)).symm

variable {W : Type*} [AddCommGroup W] [Module k W]

/-- Occurrence as a subquotient after inducing through the intermediate subgroup. -/
def coindOrbitIntermediateOccurrence
    (φ : H →* G) (hφ : Function.Injective φ)
    (Q : Subgroup G) (ψ : Q →* L)
    (q : DoubleCoset.Quotient (φ.range : Set G) Q) (τ : Representation k H V)
    (P : Subgroup L) (h : coindOrbitLeviImage φ Q ψ q.out ≤ P)
    (α : Representation k L W) : Prop :=
  let S := coindOrbitLeviImage φ Q ψ q.out
  let δ := coindOrbitLeviInducingRepresentation φ hφ Q ψ q.out τ
  let τP := induced (S.subgroupOf P) (δ.comp (Subgroup.subgroupOfEquivOfLe h).toMonoidHom)
  letI : AddCommGroup (InducedSpace P τP) := Module.addCommMonoidToAddCommGroup k
  IsSubquotient (V := InducedSpace P τP) α (induced P τP)

/-- Subquotients of a Mackey piece occur in the corresponding intermediate induction. -/
theorem coindOrbitJacquetSubquotientIntermediate
    (φ : H →* G) (hφ : Function.Injective φ)
    (Q : Subgroup G) (ψ : Q →* L) (hψ : Function.Surjective ψ)
    (q : DoubleCoset.Quotient (φ.range : Set G) Q) (τ : Representation k H V)
    (P : Subgroup L) (h : coindOrbitLeviImage φ Q ψ q.out ≤ P)
    (α : Representation k L W)
    (hα : letI : AddCommGroup (Representation.coindV φ τ) :=
        Module.addCommMonoidToAddCommGroup k
      letI : AddCommGroup (coindJacquetSpace φ Q ψ τ) := Module.addCommMonoidToAddCommGroup k
      IsSubquotient α (coindOrbitJacquetProjection φ Q ψ hψ τ q).range.toRepresentation) :
    coindOrbitIntermediateOccurrence φ hφ Q ψ q τ P h α := by
  let : AddCommGroup (Representation.coindV φ τ) := Module.addCommMonoidToAddCommGroup k
  let : AddCommGroup (coindJacquetSpace φ Q ψ τ) := Module.addCommMonoidToAddCommGroup k
  let S := coindOrbitLeviImage φ Q ψ q.out
  let δ := coindOrbitLeviInducingRepresentation φ hφ Q ψ q.out τ
  let τP := induced (S.subgroupOf P) (δ.comp (Subgroup.subgroupOfEquivOfLe h).toMonoidHom)
  let : AddCommGroup (InducedSpace P τP) := Module.addCommMonoidToAddCommGroup k
  let e := coindOrbitJacquetIntermediateInductionEquiv φ hφ Q ψ hψ q τ P h
  exact hα.trans (IsSubquotient.of_surjective e.symm.toIntertwiningMap e.symm.surjective)

variable {X : Type*} [AddCommGroup X] [Module k X]

/-- If a representation embeds in coinduction and its Jacquet module
surjects onto an irreducible, that irreducible occurs in the intermediate
induction for one Mackey double coset. -/
theorem coindJacquet_subquotient_of_embedding_intermediate [Finite G]
    (φ : H →* G) (hφ : Function.Injective φ) (Q : Subgroup G)
    (ψ : Q →* L) (hψ : Function.Surjective ψ) (τ : Representation k H V)
    (ρ : Representation k G X) (α : Representation k L W) [Representation.IsIrreducible α]
    (I : ρ.IntertwiningMap (Representation.coind φ τ)) (hI : Function.Injective I)
    (T : (surjectiveJacquet ψ hψ (ρ.comp Q.subtype)).IntertwiningMap α)
    (hT : Function.Surjective T)
    (P : DoubleCoset.Quotient (φ.range : Set G) Q → Subgroup L)
    (hP : ∀ q, coindOrbitLeviImage φ Q ψ q.out ≤ P q) :
    ∃ q, coindOrbitIntermediateOccurrence φ hφ Q ψ q τ (P q) (hP q) α := by
  let : AddCommGroup (Representation.coindV φ τ) := Module.addCommMonoidToAddCommGroup k
  let : AddCommGroup (coindJacquetSpace φ Q ψ τ) := Module.addCommMonoidToAddCommGroup k
  obtain ⟨q, hq⟩ := coindJacquet_subquotient_of_embedding φ Q ψ hψ τ ρ α I hI T hT
  exact ⟨q, coindOrbitJacquetSubquotientIntermediate φ hφ Q ψ hψ q τ (P q) (hP q) α hq⟩

end FiniteGeneralLinear
