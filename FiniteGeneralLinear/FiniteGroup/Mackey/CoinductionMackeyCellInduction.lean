module

public import FiniteGeneralLinear.FiniteGroup.Mackey.CoinductionMackeyStabilizer

/-!
# The induced representation on a Mackey cell

For an injective inducing homomorphism, a double-coset piece of the
restricted coinduced representation is induced from the corresponding
intersection subgroup. The inverse map extends a function by covariance on
the chosen cell and by zero elsewhere. The construction is valid without
finiteness or semisimplicity assumptions.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G H V : Type*} [Field k] [Group G] [Group H]
  [AddCommGroup V] [Module k V]

/-- The covariance rule gives the same value for any two factorizations
through the chosen double-coset representative. -/
theorem coindOrbit_extension_independence (φ : H →* G) (hφ : Function.Injective φ)
    (Q : Subgroup G) (w : G) (τ : Representation k H V)
    (f : InducedSpace (coindOrbitRightStabilizer φ Q w)
      (τ.comp (coindOrbitStabilizerToSource φ hφ Q w)))
    (a a' : H) (b b' : Q)
    (he : φ a * w * b.val = φ a' * w * b'.val) :
    τ a (f.val b) = τ a' (f.val b') := by
  have hrel : φ (a'⁻¹ * a) * w = w * ((b' * b⁻¹ : Q) : G) := by
    simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv]
    calc
      (φ a')⁻¹ * φ a * w =
          (φ a')⁻¹ * (φ a * w * b.val) * b.val⁻¹ := by group
      _ = (φ a')⁻¹ * (φ a' * w * b'.val) * b.val⁻¹ := by rw [he]
      _ = w * (b'.val * b.val⁻¹) := by group
  let s : coindOrbitRightStabilizer φ Q w := ⟨b' * b⁻¹, by
    change (MulAut.conj w) ((b' * b⁻¹ : Q) : G) ∈ φ.range
    refine ⟨a'⁻¹ * a, ?_⟩
    simp only [MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv]
    calc
      φ (a'⁻¹ * a) = (φ (a'⁻¹ * a) * w) * w⁻¹ := by group
      _ = (w * (b'.val * b.val⁻¹)) * w⁻¹ := by
        simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using congrArg (fun x : G => x * w⁻¹) hrel
      _ = w * (b'.val * b.val⁻¹) * w⁻¹ := by rfl⟩
  have hsource : coindOrbitStabilizerToSource φ hφ Q w s = a'⁻¹ * a := by
    apply hφ
    rw [coindOrbitStabilizerToSource_apply]
    have hs : φ (a'⁻¹ * a) = w * s.val.val * w⁻¹ := by
      change φ (a'⁻¹ * a) = w * (b'.val * b.val⁻¹) * w⁻¹
      calc
        φ (a'⁻¹ * a) = (φ (a'⁻¹ * a) * w) * w⁻¹ := by group
        _ = (w * (b'.val * b.val⁻¹)) * w⁻¹ := by
          simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using
            congrArg (fun x : G => x * w⁻¹) hrel
        _ = w * (b'.val * b.val⁻¹) * w⁻¹ := by rfl
    exact hs.symm
  have hs : s.val * b = b' := by
    change (b' * b⁻¹) * b = b'
    group
  have hf : f.val b' = τ (a'⁻¹ * a) (f.val b) := by
    have hf' := f.property s b
    change f.val (s.val * b) =
      τ (coindOrbitStabilizerToSource φ hφ Q w s) (f.val b) at hf'
    rw [hs, hsource] at hf'
    exact hf'
  calc
    τ a (f.val b) = τ (a' * (a'⁻¹ * a)) (f.val b) := by simp
    _ = τ a' (τ (a'⁻¹ * a) (f.val b)) := by rw [map_mul]; rfl
    _ = τ a' (f.val b') := by rw [hf]

/-- Choose factors of an element in the selected double coset. -/
def coindOrbitFactors (φ : H →* G) (Q : Subgroup G) (w g : G)
    (hg : DoubleCoset.mk φ.range Q g = DoubleCoset.mk φ.range Q w) :
    {p : H × Q // g = φ p.1 * w * p.2.val} := by
  apply Classical.choice
  obtain ⟨a, ha, b, hb, he⟩ := DoubleCoset.eq.mp hg.symm
  obtain ⟨u, hu⟩ := ha
  exact ⟨⟨(u, ⟨b, hb⟩), by simpa [hu] using he⟩⟩

open Classical in
/-- Extend an induced function by covariance on one cell and zero
outside it. -/
def coindOrbitExtendFunction (φ : H →* G) (Q : Subgroup G) (w : G)
    (τ : Representation k H V) (hφ : Function.Injective φ)
    (f : InducedSpace (coindOrbitRightStabilizer φ Q w)
      (τ.comp (coindOrbitStabilizerToSource φ hφ Q w))) (g : G) : V :=
  if hg : DoubleCoset.mk φ.range Q g = DoubleCoset.mk φ.range Q w then
    τ (coindOrbitFactors φ Q w g hg).val.1 (f.val (coindOrbitFactors φ Q w g hg).val.2)
  else 0

/-- On a chosen factorization, the extension is given by the covariance
formula. -/
theorem coindOrbitExtend_at (φ : H →* G) (hφ : Function.Injective φ)
    (Q : Subgroup G) (w : G) (τ : Representation k H V)
    (f : InducedSpace (coindOrbitRightStabilizer φ Q w)
      (τ.comp (coindOrbitStabilizerToSource φ hφ Q w))) (a : H) (b : Q) :
    coindOrbitExtendFunction φ Q w τ hφ f (φ a * w * b.val) = τ a (f.val b) := by
  classical
  have hg : DoubleCoset.mk φ.range Q (φ a * w * b.val) = DoubleCoset.mk φ.range Q w := by
    calc
      DoubleCoset.mk φ.range Q (φ a * w * b.val) = DoubleCoset.mk φ.range Q (φ a * w) :=
        DoubleCoset.mk_mul_mem b _
      _ = DoubleCoset.mk φ.range Q w :=
        DoubleCoset.mk_mem_mul (H := φ.range) (K := Q) ⟨φ a, ⟨a, rfl⟩⟩ w
  rw [coindOrbitExtendFunction, dite_eq_left hg]
  apply coindOrbit_extension_independence φ hφ Q w τ f
  exact (coindOrbitFactors φ Q w _ hg).property.symm

/-- The extension satisfies the left covariance required for coinduction. -/
theorem coindOrbitExtend_left_covariant (φ : H →* G) (hφ : Function.Injective φ)
    (Q : Subgroup G) (w : G) (τ : Representation k H V)
    (f : InducedSpace (coindOrbitRightStabilizer φ Q w)
      (τ.comp (coindOrbitStabilizerToSource φ hφ Q w))) (a : H) (g : G) :
    coindOrbitExtendFunction φ Q w τ hφ f (φ a * g) =
      τ a (coindOrbitExtendFunction φ Q w τ hφ f g) := by
  classical
  by_cases hg : DoubleCoset.mk φ.range Q g = DoubleCoset.mk φ.range Q w
  · obtain ⟨⟨a', b'⟩, hfac⟩ := coindOrbitFactors φ Q w g hg
    have he : φ a * g = φ (a * a') * w * b'.val := by rw [hfac, map_mul]; group
    rw [he, coindOrbitExtend_at, hfac, coindOrbitExtend_at, map_mul]
    rfl
  · have hgg : DoubleCoset.mk φ.range Q (φ a * g) ≠ DoubleCoset.mk φ.range Q w := by
      rw [DoubleCoset.mk_mem_mul (H := φ.range) (K := Q) ⟨φ a, ⟨a, rfl⟩⟩ g]
      exact hg
    rw [coindOrbitExtendFunction, dite_eq_right hgg, coindOrbitExtendFunction,
      dite_eq_right hg, map_zero]

/-- View the extension as a coinduced function on the ambient group. -/
def coindOrbitExtend (φ : H →* G) (hφ : Function.Injective φ)
    (Q : Subgroup G) (w : G) (τ : Representation k H V)
    (f : InducedSpace (coindOrbitRightStabilizer φ Q w)
      (τ.comp (coindOrbitStabilizerToSource φ hφ Q w))) : Representation.coindV φ τ :=
  ⟨coindOrbitExtendFunction φ Q w τ hφ f,
    fun a g => coindOrbitExtend_left_covariant φ hφ Q w τ f a g⟩

/-- The extension lies in the chosen double-coset piece. -/
theorem coindOrbitExtend_supported (φ : H →* G) (hφ : Function.Injective φ)
    (Q : Subgroup G) (w : G) (τ : Representation k H V)
    (f : InducedSpace (coindOrbitRightStabilizer φ Q w)
      (τ.comp (coindOrbitStabilizerToSource φ hφ Q w))) :
    coindOrbitProjection φ Q τ (DoubleCoset.mk φ.range Q w) (coindOrbitExtend φ hφ Q w τ f) =
      coindOrbitExtend φ hφ Q w τ f := by
  classical
  apply Subtype.ext
  funext g
  rw [coindOrbitProjection_apply]
  by_cases hg : DoubleCoset.mk φ.range Q g = DoubleCoset.mk φ.range Q w
  · rw [ite_eq_left hg]
  · have hz : (coindOrbitExtend φ hφ Q w τ f).val g = 0 := by
      change coindOrbitExtendFunction φ Q w τ hφ f g = 0
      rw [coindOrbitExtendFunction, dite_eq_right hg]
    rw [ite_eq_right hg, hz]

/-- Every function induced from the stabilizer comes from the orbit piece. -/
theorem coindOrbitPieceToInduced_surjective (φ : H →* G) (hφ : Function.Injective φ)
    (Q : Subgroup G) (w : G) (τ : Representation k H V) :
    Function.Surjective (coindOrbitPieceToInduced φ hφ Q w τ) := by
  intro f
  let t := coindOrbitExtend φ hφ Q w τ f
  let v : (coindOrbitProjection φ Q τ (DoubleCoset.mk φ.range Q w)).range.toSubmodule :=
    ⟨t, ⟨t, coindOrbitExtend_supported φ hφ Q w τ f⟩⟩
  refine ⟨v, ?_⟩
  apply Subtype.ext
  funext b
  rw [coindOrbitPieceToInduced_apply]
  change coindOrbitExtendFunction φ Q w τ hφ f (w * b.val) = f.val b
  have he := coindOrbitExtend_at φ hφ Q w τ f 1 b
  simpa using he

/-- A double-coset piece of restricted coinduction is the induction from
its conjugate intersection subgroup. -/
def coindOrbitPieceEquiv (φ : H →* G) (hφ : Function.Injective φ)
    (Q : Subgroup G) (w : G) (τ : Representation k H V) :
    letI : AddCommGroup (Representation.coindV φ τ) := Module.addCommMonoidToAddCommGroup k
    let P := coindOrbitProjection φ Q τ (DoubleCoset.mk φ.range Q w)
    P.range.toRepresentation.Equiv
      (induced (coindOrbitRightStabilizer φ Q w)
        (τ.comp (coindOrbitStabilizerToSource φ hφ Q w))) := by
  let : AddCommGroup (Representation.coindV φ τ) := Module.addCommMonoidToAddCommGroup k
  let T := coindOrbitPieceToInduced φ hφ Q w τ
  exact Representation.Equiv.mk
    (LinearEquiv.ofBijective T.toLinearMap
      ⟨coindOrbitPieceToInduced_injective φ hφ Q w τ,
        coindOrbitPieceToInduced_surjective φ hφ Q w τ⟩)
    T.isIntertwining'

end FiniteGeneralLinear
