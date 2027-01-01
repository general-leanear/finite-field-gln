module

public import FiniteGeneralLinear.FiniteGroup.Constituents.SubrepresentationFunctors
public import FiniteGeneralLinear.FiniteGroup.Mackey.MackeyDecomposition

/-!
# Fixed vectors on coinduction cells

Evaluation of a subgroup-fixed coinduced function at `g` is fixed by the
intersection of the inducing group with the conjugate subgroup. This extends
the single-cell evaluation to coinduction along an arbitrary group
homomorphism and shows that an embedded representation with a nonzero fixed
vector forces a nonzero fixed vector in one of these intersections. No
finiteness or coefficient-characteristic hypothesis is needed.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G H V X : Type*} [Field k] [Group G] [Group H]
  [AddCommGroup V] [Module k V] [AddCommGroup X] [Module k X]

/-- Elements of the inducing group whose images lie in the conjugate
`g N g⁻¹`. -/
def coindMackeyIntersection (φ : H →* G) (N : Subgroup G) (g : G) : Subgroup H :=
  N.comap ((MulAut.conj g⁻¹).toMonoidHom.comp φ)

/-- For subgroup induction this is the existing Mackey intersection,
expressed as a subgroup of the inducing group. -/
theorem coindMackeyIntersection_subtype (K N : Subgroup G) (g : G) :
    coindMackeyIntersection K.subtype N g = (conjugateIntersection N K g).comap K.subtype := by
  ext h
  change (MulAut.conj g⁻¹) (h : G) ∈ N ↔
    (h : G) ∈ K ∧ (MulAut.conj g⁻¹) (h : G) ∈ N
  simp only [h.property, true_and]

/-- Evaluating a fixed coinduced function gives a fixed vector for the
corresponding Mackey intersection in the inducing representation. -/
theorem coind_invariant_evaluation (φ : H →* G) (N : Subgroup G)
    (τ : Representation k H V)
    (f : Representation.invariants ((Representation.coind φ τ).comp N.subtype)) (g : G) :
    f.val.val g ∈ Representation.invariants (τ.comp (coindMackeyIntersection φ N g).subtype) := by
  intro h
  change τ h.val (f.val.val g) = f.val.val g
  have hh : g⁻¹ * φ h.val * g ∈ N := by
    have h' := h.property
    change (MulAut.conj g⁻¹) (φ h.val) ∈ N at h'
    simpa only [MulAut.conj_apply, inv_inv] using h'
  let n : N := ⟨g⁻¹ * φ h.val * g, hh⟩
  have he : φ h.val * g = g * n.val := by
    change φ h.val * g = g * (g⁻¹ * φ h.val * g)
    group
  calc
    τ h.val (f.val.val g) = f.val.val (φ h.val * g) := (f.val.property h.val g).symm
    _ = f.val.val (g * n.val) := congrArg f.val.val he
    _ = f.val.val g := by
      have hv := congrArg (fun z : Representation.coindV φ τ => z.val g) (f.property n)
      exact hv

/-- A nonzero fixed coinduced function has a nonzero value fixed by one of
the Mackey intersections. -/
theorem exists_nonzero_coind_intersection_fixed (φ : H →* G) (N : Subgroup G)
    (τ : Representation k H V)
    (f : Representation.invariants ((Representation.coind φ τ).comp N.subtype)) (hf : f ≠ 0) :
    ∃ g : G, ∃ v : V, v ≠ 0 ∧
      v ∈ Representation.invariants (τ.comp (coindMackeyIntersection φ N g).subtype) := by
  have hg : ∃ g, f.val.val g ≠ 0 := by
    by_contra! hn
    apply hf
    apply Subtype.ext
    apply Subtype.ext
    funext g
    exact hn g
  obtain ⟨g, hg⟩ := hg
  exact ⟨g, f.val.val g, hg, coind_invariant_evaluation φ N τ f g⟩

/-- If a representation embeds in coinduction, each nonzero subgroup-fixed
vector gives a nonzero fixed vector at a Mackey intersection. -/
theorem exists_intersection_fixed_of_embedding (φ : H →* G) (N : Subgroup G)
    (ρ : Representation k G X) (τ : Representation k H V)
    (A : ρ.IntertwiningMap (Representation.coind φ τ)) (hA : Function.Injective A)
    (x : Representation.invariants (ρ.comp N.subtype)) (hx : x ≠ 0) :
    ∃ g : G, ∃ v : V, v ≠ 0 ∧
      v ∈ Representation.invariants (τ.comp (coindMackeyIntersection φ N g).subtype) := by
  let f : Representation.invariants ((Representation.coind φ τ).comp N.subtype) :=
    ⟨A x.val, fun n => by
      change (Representation.coind φ τ) n.val (A x.val) = A x.val
      rw [← A.isIntertwining]
      exact congrArg A (x.property n)⟩
  have hf : f ≠ 0 := by
    intro h
    apply hx
    apply Subtype.ext
    apply hA
    have he := congrArg Subtype.val h
    simpa [f] using he
  exact exists_nonzero_coind_intersection_fixed φ N τ f hf

end FiniteGeneralLinear
