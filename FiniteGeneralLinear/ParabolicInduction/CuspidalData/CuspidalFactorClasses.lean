module

public import FiniteGeneralLinear.ParabolicInduction.CuspidalData.CuspidalInnerProduct
public import Mathlib.Data.Fintype.Perm

/-!
# Cuspidal factor classes and matching permutations

The degree and irreducible character together give a common type in which to
compare factors of different general linear groups. The matching count from
Theorem 3.18 is the usual count of label-preserving bijections.

## References

- Carmon2023, §5.1, branching tables (5.1)–(5.2), and Lemmas 5.2–5.4
(cuspidal Speh and Steinberg
  induction).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F k : Type*} [Field F] [Finite F] [Field k] [CharZero k] [IsAlgClosed k]

/-- Isomorphism classes of irreducibles, with their degree recorded. -/
abbrev GeneralLinearIrreducible (F k : Type*) [Field F] [Field k] :=
  Σ n, IrreducibleCharacter k (GeneralLinear n F)

/-- The degree and character of an irreducible matrix-group representation. -/
def generalLinearIrreducibleClass {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    (ρ : Representation k (GeneralLinear n F) V) [Representation.IsIrreducible ρ] :
    GeneralLinearIrreducible F k := ⟨n, IrreducibleCharacter.ofRepresentation ρ⟩

/-- Equality of classes means equivalence after transporting equal degrees. -/
theorem generalLinearIrreducibleClass_eq_iff {m n : ℕ} {V W : Type*}
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup W] [Module k W] [Module.Finite k W]
    (ρ : Representation k (GeneralLinear m F) V) (σ : Representation k (GeneralLinear n F) W)
    [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ] :
    generalLinearIrreducibleClass ρ = generalLinearIrreducibleClass σ ↔
      ∃ h : m = n, Nonempty (ρ.Equiv (σ.comp (generalLinearCongr h).toMonoidHom)) := by
  constructor
  · intro he
    have h : m = n := congrArg Sigma.fst he
    subst n
    refine ⟨rfl, ?_⟩
    have hχ : IrreducibleCharacter.ofRepresentation ρ = IrreducibleCharacter.ofRepresentation σ :=
      eq_of_heq (Sigma.mk.inj he).2
    exact (irreducible_equiv_iff_character_eq ρ σ).mpr (congrArg Subtype.val hχ)
  · rintro ⟨h, ⟨e⟩⟩
    subst n
    have hχ : IrreducibleCharacter.ofRepresentation ρ = IrreducibleCharacter.ofRepresentation σ :=
      Subtype.ext (Representation.char_iso e)
    exact congrArg (Sigma.mk m) hχ

/-- Bijections preserving the labels of two finite families. -/
abbrev LabelMatching {I J C : Type*} (f : I → C) (g : J → C) :=
  {e : I ≃ J // ∀ i, f i = g (e i)}

variable {n : ℕ} {μ ν : Composition n}
  {V : Fin μ.length → Type*} {W : Fin ν.length → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, Module.Finite k (V i)]
  [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)] [∀ j, Module.Finite k (W j)]

/-- The degree-and-equivalence matchings are exactly the matchings of irreducible classes. -/
def cuspidalMatchingEquiv
    (π : ∀ i, Representation k (GeneralLinear (μ.blocksFun i) F) (V i))
    (τ : ∀ j, Representation k (GeneralLinear (ν.blocksFun j) F) (W j))
    [∀ i, Representation.IsIrreducible (π i)] [∀ j, Representation.IsIrreducible (τ j)] :
    CuspidalMatching π τ ≃ LabelMatching (fun i => generalLinearIrreducibleClass (π i))
      (fun j => generalLinearIrreducibleClass (τ j)) where
  toFun e := ⟨e.val.val, fun i => (generalLinearIrreducibleClass_eq_iff _ _).mpr
    ⟨e.val.property i, e.property i⟩⟩
  invFun e :=
    ⟨⟨e.val, fun i => congrArg Sigma.fst (e.property i)⟩, fun i => by
      obtain ⟨h, he⟩ := (generalLinearIrreducibleClass_eq_iff _ _).mp (e.property i)
      exact he⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Theorem 3.18 in the common type of degree-labelled irreducible classes. -/
theorem finrank_cuspidal_products_eq_card_labelMatching
    (π : ∀ i, Representation k (GeneralLinear (μ.blocksFun i) F) (V i))
    (τ : ∀ j, Representation k (GeneralLinear (ν.blocksFun j) F) (W j))
    [∀ i, Representation.IsIrreducible (π i)] [∀ j, Representation.IsIrreducible (τ j)]
    (hπ : ∀ i, IsCuspidal (π i)) (hτ : ∀ j, IsCuspidal (τ j)) :
    Module.finrank k ((parabolicProduct μ π).IntertwiningMap (parabolicProduct ν τ)) =
      Nat.card (LabelMatching (fun i => generalLinearIrreducibleClass (π i))
        (fun j => generalLinearIrreducibleClass (τ j))) := by
  rw [finrank_cuspidal_products π τ hπ hτ]
  exact Nat.card_congr (cuspidalMatchingEquiv π τ)

end FiniteGeneralLinear
