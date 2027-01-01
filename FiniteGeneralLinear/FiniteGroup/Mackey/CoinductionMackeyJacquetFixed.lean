module

public import FiniteGeneralLinear.FiniteGroup.Mackey.CoinductionMackeyJacquetIntermediate
public import FiniteGeneralLinear.FiniteGroup.Mackey.CoinductionMackeyFixed

/-!
# Fixed vectors in the Mackey cell carrying a Jacquet subquotient

A nonzero subquotient of a Jacquet Mackey cell forces a nonzero fixed vector
in the inducing representation for the conjugate intersection with the
quotient kernel. The same double coset carries the subquotient and the fixed
vector. This refines the existence of an intersection-fixed vector without
semisimplicity or a group-order assumption.
-/

@[expose] public section

noncomputable section
namespace FiniteGeneralLinear

variable {k G H L V W : Type*} [Field k] [Group G] [Group H] [Group L]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- An ambient representation containing a nonzero subquotient is nontrivial. -/
theorem IsSubquotient.nontrivial_ambient {ρ : Representation k G W} {τ : Representation k G V}
    [Nontrivial W] (h : IsSubquotient ρ τ) : Nontrivial V := by
  obtain ⟨S, T, hT⟩ := h
  let : Nontrivial S.toSubmodule := hT.nontrivial
  exact (show Function.Injective (fun x : S.toSubmodule => (x : V)) from
    Subtype.val_injective).nontrivial

/-- Every element of the inducing-side intersection comes from the actual
right stabilizer, with its ambient value given by conjugation. -/
theorem exists_coindOrbitStabilizer_source
    (φ : H →* G) (hφ : Function.Injective φ) (Q : Subgroup G) (w : G)
    (a : H) (ha : a ∈ coindMackeyIntersection φ Q w) :
    ∃ s : coindOrbitRightStabilizer φ Q w,
      coindOrbitStabilizerToSource φ hφ Q w s = a ∧
      s.val.val = w⁻¹ * φ a * w := by
  change (MulAut.conj w⁻¹) (φ a) ∈ Q at ha
  simp only [MulAut.conj_apply, inv_inv] at ha
  let p : Q := ⟨w⁻¹ * φ a * w, ha⟩
  have hc : w * p.val * w⁻¹ = φ a := by
    change w * (w⁻¹ * φ a * w) * w⁻¹ = φ a
    group
  have hp : p ∈ coindOrbitRightStabilizer φ Q w := by
    change w * p.val * w⁻¹ ∈ φ.range
    exact ⟨a, hc.symm⟩
  refine ⟨⟨p, hp⟩, ?_, rfl⟩
  apply hφ
  rw [coindOrbitStabilizerToSource_apply]
  exact hc

/-- The source image of the stabilizer kernel is the conjugate kernel intersection. -/
theorem coindOrbitStabilizer_kernel_image
    (φ : H →* G) (hφ : Function.Injective φ) (Q : Subgroup G) (ψ : Q →* L) (w : G) :
    ((subgroupImageMap ψ (coindOrbitRightStabilizer φ Q w)).ker).map
        (coindOrbitStabilizerToSource φ hφ Q w) =
      coindMackeyIntersection φ (ψ.ker.map Q.subtype) w := by
  ext a
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hp : ψ s.val = 1 := congrArg Subtype.val hs
    change (MulAut.conj w⁻¹) (φ (coindOrbitStabilizerToSource φ hφ Q w s)) ∈
      ψ.ker.map Q.subtype
    simp only [MulAut.conj_apply, inv_inv]
    rw [coindOrbitStabilizerToSource_apply, Subgroup.mem_map]
    refine ⟨s.val, hp, ?_⟩
    change s.val.val = w⁻¹ * (w * s.val.val * w⁻¹) * w
    group
  · intro ha
    change (MulAut.conj w⁻¹) (φ a) ∈ ψ.ker.map Q.subtype at ha
    simp only [MulAut.conj_apply, inv_inv] at ha
    obtain ⟨p, hp, he⟩ := Subgroup.mem_map.mp ha
    have haQ : a ∈ coindMackeyIntersection φ Q w := by
      change (MulAut.conj w⁻¹) (φ a) ∈ Q
      simp only [MulAut.conj_apply, inv_inv]
      rw [← he]
      exact p.property
    obtain ⟨s, hsa, hsval⟩ := exists_coindOrbitStabilizer_source φ hφ Q w a haQ
    have hsp : s.val = p := Subtype.ext (hsval.trans he.symm)
    have hs : s ∈ (subgroupImageMap ψ (coindOrbitRightStabilizer φ Q w)).ker := by
      apply Subtype.ext
      change ψ s.val = 1
      rw [hsp]
      exact hp
    exact ⟨s, hs, hsa⟩

/-- A nonzero cell subquotient forces a nonzero fixed vector for its stabilizer kernel. -/
theorem coindOrbitJacquet_subquotient_has_intersection_fixed
    (φ : H →* G) (hφ : Function.Injective φ) (Q : Subgroup G)
    (ψ : Q →* L) (hψ : Function.Surjective ψ)
    (q : DoubleCoset.Quotient (φ.range : Set G) Q) (τ : Representation k H V)
    (α : Representation k L W) [Nontrivial W]
    (hα : letI : AddCommGroup (Representation.coindV φ τ) :=
        Module.addCommMonoidToAddCommGroup k
      letI : AddCommGroup (coindJacquetSpace φ Q ψ τ) := Module.addCommMonoidToAddCommGroup k
      IsSubquotient α (coindOrbitJacquetProjection φ Q ψ hψ τ q).range.toRepresentation) :
    ∃ v : V, v ≠ 0 ∧
      ∀ u : (subgroupImageMap ψ (coindOrbitRightStabilizer φ Q q.out)).ker,
        τ (coindOrbitStabilizerToSource φ hφ Q q.out u.val) v = v := by
  let : AddCommGroup (Representation.coindV φ τ) := Module.addCommMonoidToAddCommGroup k
  let : AddCommGroup (coindJacquetSpace φ Q ψ τ) := Module.addCommMonoidToAddCommGroup k
  let S := coindOrbitRightStabilizer φ Q q.out
  let η := subgroupImageMap ψ S
  let δ := τ.comp (coindOrbitStabilizerToSource φ hφ Q q.out)
  let J := Representation.invariants (δ.comp η.ker.subtype)
  let τJ := coindOrbitLeviInducingRepresentation φ hφ Q ψ q.out τ
  have hsub := coindOrbitJacquetSubquotientInduced φ hφ Q ψ hψ q τ α hα
  let : Nontrivial (InducedSpace (coindOrbitLeviImage φ Q ψ q.out) τJ) := hsub.nontrivial_ambient
  have hJ : Nontrivial J := by
    by_contra hn
    let : Subsingleton J := not_nontrivial_iff_subsingleton.mp hn
    let : Subsingleton (InducedSpace (coindOrbitLeviImage φ Q ψ q.out) τJ) := inferInstance
    exact (not_nontrivial (InducedSpace (coindOrbitLeviImage φ Q ψ q.out) τJ)) inferInstance
  let : Nontrivial J := hJ
  obtain ⟨v, hv⟩ := exists_ne (0 : J)
  refine ⟨v.val, ?_, ?_⟩
  · intro he
    apply hv
    exact Subtype.ext he
  · intro u
    exact v.property u

/-- The same vector is fixed by the corresponding conjugate kernel intersection. -/
theorem coindOrbitJacquet_subquotient_has_mackey_fixed
    (φ : H →* G) (hφ : Function.Injective φ) (Q : Subgroup G)
    (ψ : Q →* L) (hψ : Function.Surjective ψ)
    (q : DoubleCoset.Quotient (φ.range : Set G) Q) (τ : Representation k H V)
    (α : Representation k L W) [Nontrivial W]
    (hα : letI : AddCommGroup (Representation.coindV φ τ) :=
        Module.addCommMonoidToAddCommGroup k
      letI : AddCommGroup (coindJacquetSpace φ Q ψ τ) := Module.addCommMonoidToAddCommGroup k
      IsSubquotient α (coindOrbitJacquetProjection φ Q ψ hψ τ q).range.toRepresentation) :
    ∃ v : V, v ≠ 0 ∧
      v ∈ Representation.invariants
        (τ.comp (coindMackeyIntersection φ (ψ.ker.map Q.subtype) q.out).subtype) := by
  obtain ⟨v, hv, hfix⟩ := coindOrbitJacquet_subquotient_has_intersection_fixed
    φ hφ Q ψ hψ q τ α hα
  refine ⟨v, hv, ?_⟩
  intro a
  have ha : a.val ∈ ((subgroupImageMap ψ (coindOrbitRightStabilizer φ Q q.out)).ker).map
      (coindOrbitStabilizerToSource φ hφ Q q.out) := by
    rw [coindOrbitStabilizer_kernel_image]
    exact a.property
  obtain ⟨s, hs, hsa⟩ := Subgroup.mem_map.mp ha
  have h := hfix ⟨s, hs⟩
  change τ (coindOrbitStabilizerToSource φ hφ Q q.out s) v = v at h
  change τ a.val v = v
  rw [← hsa]
  exact h

variable {X : Type*} [AddCommGroup X] [Module k X]

/-- An embedding and an irreducible Jacquet quotient give a cell carrying both data. -/
theorem coindJacquet_subquotient_and_fixed_of_embedding [Finite G]
    (φ : H →* G) (hφ : Function.Injective φ) (Q : Subgroup G)
    (ψ : Q →* L) (hψ : Function.Surjective ψ) (τ : Representation k H V)
    (ρ : Representation k G X) (α : Representation k L W) [Representation.IsIrreducible α]
    (I : ρ.IntertwiningMap (Representation.coind φ τ)) (hI : Function.Injective I)
    (T : (surjectiveJacquet ψ hψ (ρ.comp Q.subtype)).IntertwiningMap α)
    (hT : Function.Surjective T) :
    letI : AddCommGroup (coindJacquetSpace φ Q ψ τ) := Module.addCommMonoidToAddCommGroup k
    ∃ q : DoubleCoset.Quotient (φ.range : Set G) Q,
      IsSubquotient α (coindOrbitJacquetProjection φ Q ψ hψ τ q).range.toRepresentation ∧
      ∃ v : V, v ≠ 0 ∧
        v ∈ Representation.invariants
          (τ.comp (coindMackeyIntersection φ (ψ.ker.map Q.subtype) q.out).subtype) := by
  let : AddCommGroup (Representation.coindV φ τ) := Module.addCommMonoidToAddCommGroup k
  let : AddCommGroup (coindJacquetSpace φ Q ψ τ) := Module.addCommMonoidToAddCommGroup k
  let : Nontrivial W := irreducible_nontrivial α
  obtain ⟨q, hq⟩ := coindJacquet_subquotient_of_embedding φ Q ψ hψ τ ρ α I hI T hT
  exact ⟨q, hq, coindOrbitJacquet_subquotient_has_mackey_fixed φ hφ Q ψ hψ q τ α hq⟩

/-- The same cell carries the irreducible subquotient, its occurrence in an
intermediate induction, and a fixed vector at the kernel intersection. -/
theorem coindJacquet_subquotient_fixed_intermediate_of_embedding [Finite G]
    (φ : H →* G) (hφ : Function.Injective φ) (Q : Subgroup G)
    (ψ : Q →* L) (hψ : Function.Surjective ψ) (τ : Representation k H V)
    (ρ : Representation k G X) (α : Representation k L W) [Representation.IsIrreducible α]
    (I : ρ.IntertwiningMap (Representation.coind φ τ)) (hI : Function.Injective I)
    (T : (surjectiveJacquet ψ hψ (ρ.comp Q.subtype)).IntertwiningMap α)
    (hT : Function.Surjective T)
    (P : DoubleCoset.Quotient (φ.range : Set G) Q → Subgroup L)
    (hP : ∀ q, coindOrbitLeviImage φ Q ψ q.out ≤ P q) :
    letI : AddCommGroup (coindJacquetSpace φ Q ψ τ) := Module.addCommMonoidToAddCommGroup k
    ∃ q : DoubleCoset.Quotient (φ.range : Set G) Q,
      IsSubquotient α (coindOrbitJacquetProjection φ Q ψ hψ τ q).range.toRepresentation ∧
      coindOrbitIntermediateOccurrence φ hφ Q ψ q τ (P q) (hP q) α ∧
      ∃ v : V, v ≠ 0 ∧
        v ∈ Representation.invariants
          (τ.comp (coindMackeyIntersection φ (ψ.ker.map Q.subtype) q.out).subtype) := by
  let : AddCommGroup (Representation.coindV φ τ) := Module.addCommMonoidToAddCommGroup k
  let : AddCommGroup (coindJacquetSpace φ Q ψ τ) := Module.addCommMonoidToAddCommGroup k
  obtain ⟨q, hq, v, hv, hfix⟩ :=
    coindJacquet_subquotient_and_fixed_of_embedding φ hφ Q ψ hψ τ ρ α I hI T hT
  exact ⟨q, hq, coindOrbitJacquetSubquotientIntermediate φ hφ Q ψ hψ q τ (P q) (hP q) α hq,
    v, hv, hfix⟩

end FiniteGeneralLinear
