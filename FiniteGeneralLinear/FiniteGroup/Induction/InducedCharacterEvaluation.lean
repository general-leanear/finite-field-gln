module

public import FiniteGeneralLinear.FiniteGroup.Induction.InducedEvaluation
public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterLineEvaluation

/-! # Character functionals obtained by evaluating an induced section

For `K ≤ H`, evaluate an induced section at the identity and apply a
`K`-character functional on the inducing space. Every nonzero invariant
subspace has nonzero restriction when the inducing representation is
irreducible. This is the evaluation argument for `T` in Carmon's
Proposition 6.21.

## References

- Related evaluation form of Frobenius reciprocity: Carmon2023,
§2.1, Theorem 2.5; Mackey
  evaluation: Theorems 2.6–2.7.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  (H : Subgroup G) (ρ : Representation k H V) (S : Subrepresentation (induced H ρ))

/-- Restrict evaluation of an induced function against a covector to the invariant subspace `S`. -/
def inducedSubspaceFunctional (φ : Module.Dual k V) : Module.Dual k S.toSubmodule :=
  φ.comp (inducedSubspaceEvaluation H ρ S).toLinearMap

@[simp] theorem inducedSubspaceFunctional_apply (φ : Module.Dual k V) (f : S.toSubmodule) :
    inducedSubspaceFunctional H ρ S φ f = φ (f.val.val 1) := rfl

theorem inducedSubspaceFunctional_ne_zero [Representation.IsIrreducible ρ]
    (hS : S ≠ ⊥) (φ : Module.Dual k V) (hφ : φ ≠ 0) :
    inducedSubspaceFunctional H ρ S φ ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_induced_value_pairing_ne_zero H ρ S hS φ hφ
  intro hz
  exact hf (congrArg (fun L : Module.Dual k S.toSubmodule => L f) hz)

/-- Evaluation against a character covector as an equivariant functional on an induced
subrepresentation. -/
def inducedSubspaceCharacterFunctional (K : Subgroup G) (hKH : K ≤ H)
    (χ : Character k K) (φ : Module.Dual k V)
    (hφ : ∀ (u : K) (v : V), φ (ρ ⟨u.val, hKH u.property⟩ v) = (χ u : k) • φ v) :
    Representation.IntertwiningMap (S.toRepresentation.comp K.subtype)
      (characterRepresentation χ) where
  toLinearMap := inducedSubspaceFunctional H ρ S φ
  isIntertwining' u := by
    apply LinearMap.ext
    intro f
    change φ (f.val.val (1 * u.val)) = (χ u : k) • φ (f.val.val 1)
    have hf : f.val.val u.val = ρ ⟨u.val, hKH u.property⟩ (f.val.val 1) := by
      simpa only [Subgroup.subtype_apply, mul_one] using
        f.val.property ⟨u.val, hKH u.property⟩ 1
    rw [one_mul, hf]
    exact hφ u (f.val.val 1)

theorem inducedSubspaceCharacterFunctional_ne_zero [Representation.IsIrreducible ρ]
    (hS : S ≠ ⊥) (K : Subgroup G) (hKH : K ≤ H) (χ : Character k K)
    (φ : Module.Dual k V) (hφ : φ ≠ 0)
    (hc : ∀ (u : K) (v : V), φ (ρ ⟨u.val, hKH u.property⟩ v) = (χ u : k) • φ v) :
    inducedSubspaceCharacterFunctional H ρ S K hKH χ φ hc ≠ 0 := by
  intro hz
  apply inducedSubspaceFunctional_ne_zero H ρ S hS φ hφ
  exact congrArg Representation.IntertwiningMap.toLinearMap hz

theorem inducedSubspaceFunctional_action (φ : Module.Dual k V) (h : H) (f : S.toSubmodule) :
    inducedSubspaceFunctional H ρ S φ (S.toRepresentation h.val f) =
      φ (ρ h (f.val.val 1)) := by
  change φ (f.val.val (1 * h.val)) = _
  have hf : f.val.val h.val = ρ h (f.val.val 1) := by
    simpa only [Subgroup.subtype_apply, mul_one] using f.val.property h 1
  rw [one_mul, hf]

end FiniteGeneralLinear
