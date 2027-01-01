module

public import FiniteGeneralLinear.ParabolicInduction.CuspidalData.CuspidalData
public import FiniteGeneralLinear.FiniteGroup.Characters.CharacterNorm

/-!
# Cuspidal products depend only on their multisets

## References

- Carmon2023, §5.1, branching tables (5.1)–(5.2), and Lemmas 5.2–5.4
(cuspidal Speh and Steinberg
  induction).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

namespace LabelMatching

variable {I J L C : Type*} {f : I → C} {g : J → C} {h : L → C}

/-- Invert a label-preserving bijection. -/
def symm (e : LabelMatching f g) : LabelMatching g f :=
  ⟨e.val.symm, fun j => by simpa using (e.property (e.val.symm j)).symm⟩

/-- Postcomposition by a matching is a bijection on matching sets. -/
def postcomp (e : LabelMatching f g) (h : L → C) : LabelMatching h f ≃ LabelMatching h g where
  toFun p := ⟨p.val.trans e.val, fun i => (p.property i).trans (e.property (p.val i))⟩
  invFun p := ⟨p.val.trans e.val.symm,
    fun i => (p.property i).trans (e.symm.property (p.val i))⟩
  left_inv p := by apply Subtype.ext; ext i; simp
  right_inv p := by apply Subtype.ext; ext i; simp

/-- Equality of finite family multisets supplies a label-preserving bijection. -/
theorem nonempty_of_multiset_eq [Fintype I] [Fintype J]
    (he : familyMultiset f = familyMultiset g) : Nonempty (LabelMatching f g) := by
  classical
  have hc (c : C) : Fintype.card {i // f i = c} = Fintype.card {j // g j = c} := by
    have hh := congrArg (Multiset.count c) he
    simpa only [familyMultiset, Multiset.count_map, eq_comm, ← Finset.filter_val,
      ← Finset.card_def, Fintype.card_subtype] using hh
  let e := fun c => Fintype.equivOfCardEq (hc c)
  exact ⟨⟨Equiv.ofFiberEquiv e, fun i => (Equiv.ofFiberEquiv_map e i).symm⟩⟩

end LabelMatching

variable {F k : Type*} [Field F] [Finite F] [Field k] [CharZero k] [IsAlgClosed k]
  {n : ℕ} {μ ν : Composition n}
  {V : Fin μ.length → Type*} {W : Fin ν.length → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, Module.Finite k (V i)]
  [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)] [∀ j, Module.Finite k (W j)]

/-- Cuspidal products with the same inducing multiset are equivalent. -/
theorem cuspidal_products_equiv_of_multiset_eq
    (π : ∀ i, Representation k (GeneralLinear (μ.blocksFun i) F) (V i))
    (τ : ∀ j, Representation k (GeneralLinear (ν.blocksFun j) F) (W j))
    [∀ i, Representation.IsIrreducible (π i)] [∀ j, Representation.IsIrreducible (τ j)]
    (hπ : ∀ i, IsCuspidal (π i)) (hτ : ∀ j, IsCuspidal (τ j))
    (he : inducingClasses π = inducingClasses τ) :
    Nonempty ((parabolicProduct μ π).Equiv (parabolicProduct ν τ)) := by
  obtain ⟨e⟩ := LabelMatching.nonempty_of_multiset_eq he
  have h₁ : Module.finrank k ((parabolicProduct μ π).IntertwiningMap (parabolicProduct μ π)) =
      Module.finrank k ((parabolicProduct μ π).IntertwiningMap (parabolicProduct ν τ)) := by
    rw [finrank_cuspidal_products_eq_card_labelMatching π π hπ hπ,
      finrank_cuspidal_products_eq_card_labelMatching π τ hπ hτ]
    exact Nat.card_congr (e.postcomp _)
  have h₂ : Module.finrank k ((parabolicProduct ν τ).IntertwiningMap (parabolicProduct ν τ)) =
      Module.finrank k ((parabolicProduct μ π).IntertwiningMap (parabolicProduct ν τ)) := by
    rw [finrank_intertwining_comm (parabolicProduct μ π),
      finrank_cuspidal_products_eq_card_labelMatching τ τ hτ hτ,
      finrank_cuspidal_products_eq_card_labelMatching τ π hτ hπ]
    exact Nat.card_congr (e.symm.postcomp _)
  apply representation_equiv_of_norm_difference_zero
  omega

/-- Arbitrary positive cuspidal inducing data are equivalent when their class multisets agree. -/
def CuspidalData.equivOfClassesEq (D E : CuspidalData F k n) (h : D.classes = E.classes) :
    Representation.Equiv D.induced E.induced :=
  D.normalizedEquiv.trans ((Classical.choice
    (cuspidal_products_equiv_of_multiset_eq D.normalizedFactors E.normalizedFactors
      D.normalized_cuspidal E.normalized_cuspidal h)).trans E.normalizedEquiv.symm)

end FiniteGeneralLinear
