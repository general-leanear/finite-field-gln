module

public import FiniteGeneralLinear.FiniteGroup.Mackey.CoinductionMackeyOrbits
public import FiniteGeneralLinear.FiniteGroup.Induction.CoinductionReciprocity

/-!
# Evaluation of a coinduction orbit at its representative

For an injective inducing homomorphism, the intersection of its conjugate
image with the right subgroup acts on the original inducing space. Evaluation
at the double-coset representative gives an equivariant map from the orbit
piece to induction from this stabilizer. The map is injective because
covariance determines every value on the orbit.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G H V : Type*} [Field k] [Group G] [Group H]
  [AddCommGroup V] [Module k V]

/-- The stabilizer in the right subgroup of the left coset of a chosen
double-coset representative. -/
def coindOrbitRightStabilizer (φ : H →* G) (Q : Subgroup G) (w : G) : Subgroup Q :=
  φ.range.comap ((MulAut.conj w).toMonoidHom.comp Q.subtype)

/-- Conjugation by the representative maps the right stabilizer into the
image of the inducing homomorphism. -/
def coindOrbitStabilizerToImage (φ : H →* G) (Q : Subgroup G) (w : G) :
    coindOrbitRightStabilizer φ Q w →* φ.range :=
  (((MulAut.conj w).toMonoidHom.comp Q.subtype).comp
    (coindOrbitRightStabilizer φ Q w).subtype).codRestrict φ.range (fun s => s.property)

/-- Lift the conjugated stabilizer to the inducing group when its
homomorphism is injective. -/
def coindOrbitStabilizerToSource (φ : H →* G) (hφ : Function.Injective φ)
    (Q : Subgroup G) (w : G) : coindOrbitRightStabilizer φ Q w →* H :=
  (MonoidHom.ofInjective hφ).symm.toMonoidHom.comp (coindOrbitStabilizerToImage φ Q w)

/-- The lifted stabilizer element maps to its conjugate in the ambient group. -/
theorem coindOrbitStabilizerToSource_apply (φ : H →* G) (hφ : Function.Injective φ)
    (Q : Subgroup G) (w : G) (s : coindOrbitRightStabilizer φ Q w) :
    φ (coindOrbitStabilizerToSource φ hφ Q w s) = w * s.val.val * w⁻¹ := by
  change φ ((MonoidHom.ofInjective hφ).symm (coindOrbitStabilizerToImage φ Q w s)) = _
  rw [MonoidHom.apply_ofInjective_symm]
  rfl

/-- Evaluation at the representative intertwines the right stabilizer
action with its transported action on the inducing space. -/
def coindOrbitStabilizerEvaluation (φ : H →* G) (hφ : Function.Injective φ)
    (Q : Subgroup G) (w : G) (τ : Representation k H V) :
    letI : AddCommGroup (Representation.coindV φ τ) := Module.addCommMonoidToAddCommGroup k
    Representation.IntertwiningMap
      ((Representation.coind φ τ).comp (Q.subtype.comp (coindOrbitRightStabilizer φ Q w).subtype))
      (τ.comp (coindOrbitStabilizerToSource φ hφ Q w)) := by
  let : AddCommGroup (Representation.coindV φ τ) := Module.addCommMonoidToAddCommGroup k
  refine {
    toLinearMap := (LinearMap.proj w).comp (Representation.coindV φ τ).subtype
    isIntertwining' := ?_ }
  intro s
  apply LinearMap.ext
  intro f
  change f.val (w * s.val.val) =
    τ (coindOrbitStabilizerToSource φ hφ Q w s) (f.val w)
  have he : φ (coindOrbitStabilizerToSource φ hφ Q w s) * w = w * s.val.val := by
    rw [coindOrbitStabilizerToSource_apply]
    group
  rw [← he]
  exact f.property _ w

/-- The orbit piece maps equivariantly into induction from the stabilizer. -/
def coindOrbitPieceToInduced (φ : H →* G) (hφ : Function.Injective φ)
    (Q : Subgroup G) (w : G) (τ : Representation k H V) :
    letI : AddCommGroup (Representation.coindV φ τ) := Module.addCommMonoidToAddCommGroup k
    let P := coindOrbitProjection φ Q τ (DoubleCoset.mk φ.range Q w)
    Representation.IntertwiningMap P.range.toRepresentation
      (induced (coindOrbitRightStabilizer φ Q w)
        (τ.comp (coindOrbitStabilizerToSource φ hφ Q w))) := by
  let : AddCommGroup (Representation.coindV φ τ) := Module.addCommMonoidToAddCommGroup k
  let P := coindOrbitProjection φ Q τ (DoubleCoset.mk φ.range Q w)
  let S := coindOrbitRightStabilizer φ Q w
  let ev := coindOrbitStabilizerEvaluation φ hφ Q w τ
  let J : Representation.IntertwiningMap (V := P.range.toSubmodule)
      (W := Representation.coindV φ τ) (P.range.toRepresentation.comp S.subtype)
      ((Representation.coind φ τ).comp (Q.subtype.comp S.subtype)) :=
    ⟨P.range.toSubmodule.subtype, fun _ => rfl⟩
  exact (coindHomEquiv S.subtype P.range.toRepresentation
    (τ.comp (coindOrbitStabilizerToSource φ hφ Q w))).symm (ev.comp J)

/-- The induced function evaluates the original orbit function at the
representative multiplied on the right. -/
theorem coindOrbitPieceToInduced_apply (φ : H →* G) (hφ : Function.Injective φ)
    (Q : Subgroup G) (w : G) (τ : Representation k H V)
    (f : (coindOrbitProjection φ Q τ (DoubleCoset.mk φ.range Q w)).range.toSubmodule)
    (q : Q) : (coindOrbitPieceToInduced φ hφ Q w τ f).val q = f.val.val (w * q.val) := rfl

/-- Evaluation determines a coinduced function supported on one orbit. -/
theorem coindOrbitPieceToInduced_injective (φ : H →* G) (hφ : Function.Injective φ)
    (Q : Subgroup G) (w : G) (τ : Representation k H V) :
    Function.Injective (coindOrbitPieceToInduced φ hφ Q w τ) := by
  classical
  intro f f' heq
  apply Subtype.ext
  apply Subtype.ext
  funext g
  by_cases hg : DoubleCoset.mk φ.range Q g = DoubleCoset.mk φ.range Q w
  · obtain ⟨a, ha, b, hb, h⟩ := DoubleCoset.eq.mp hg.symm
    obtain ⟨u, hu⟩ := ha
    let v : Q := ⟨b, hb⟩
    have heval := congrArg
      (fun t : InducedSpace (coindOrbitRightStabilizer φ Q w)
        (τ.comp (coindOrbitStabilizerToSource φ hφ Q w)) => t.val v) heq
    rw [coindOrbitPieceToInduced_apply, coindOrbitPieceToInduced_apply] at heval
    change f.val.val (w * b) = f'.val.val (w * b) at heval
    rw [h, ← hu, mul_assoc, f.val.property, f'.val.property, heval]
  · obtain ⟨t, ht⟩ := f.property
    obtain ⟨t', ht'⟩ := f'.property
    have hf := congrArg (fun x : Representation.coindV φ τ => x.val g) ht
    have hf' := congrArg (fun x : Representation.coindV φ τ => x.val g) ht'
    change (coindOrbitProjection φ Q τ (DoubleCoset.mk φ.range Q w) t).val g =
      f.val.val g at hf
    change (coindOrbitProjection φ Q τ (DoubleCoset.mk φ.range Q w) t').val g =
      f'.val.val g at hf'
    rw [coindOrbitProjection_apply, ite_eq_right hg] at hf hf'
    rw [← hf, ← hf']

end FiniteGeneralLinear
