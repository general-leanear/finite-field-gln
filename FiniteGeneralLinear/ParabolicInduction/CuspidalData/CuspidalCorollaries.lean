module

public import FiniteGeneralLinear.ParabolicInduction.CuspidalData.CuspidalFactorClasses

/-!
# Factorial norms, irreducibility, and disjointness

Corollaries 3.19--3.21 follow from the matching-permutation formula. A product of
cuspidal irreducibles is irreducible exactly when their degree-labelled classes
are distinct. Different multisets of classes give disjoint induced representations.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

/-- The multiset of labels of a finite family. -/
def familyMultiset {I C : Type*} [Fintype I] (f : I → C) : Multiset C :=
  Finset.univ.val.map f

/-- The multiset of a family is the sum of its singleton multisets. -/
theorem familyMultiset_eq_sum {I C : Type*} [Fintype I] (f : I → C) :
    familyMultiset f = ∑ i, ({f i} : Multiset C) := by
  change Finset.univ.val.map f = (Finset.univ.val.map (fun i => ({f i} : Multiset C))).sum
  simpa only [Multiset.map_map, Function.comp_def] using
    (Multiset.sum_map_singleton (Finset.univ.val.map f)).symm

/-- A label-preserving bijection preserves the multiset.

Reference: Carmon2023, Propositions 3.2–3.4 (parabolic-induction
construction and basic
identities), and Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4,
section on parabolic induction.
-/
theorem LabelMatching.multiset_eq {I J C : Type*} [Fintype I] [Fintype J]
    {f : I → C} {g : J → C} (e : LabelMatching f g) : familyMultiset f = familyMultiset g := by
  have hf : f = g ∘ e.val := funext e.property
  simp only [familyMultiset, hf, ← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- A family has only the identity label-preserving permutation precisely when its
labels are all distinct.

Reference: Carmon2023, Propositions 3.2–3.4 (parabolic-induction
construction and basic
identities), and Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4,
section on parabolic induction.
-/
theorem card_labelMatching_self_eq_one_iff {I C : Type*} (f : I → C) :
    Nat.card (LabelMatching f f) = 1 ↔ Function.Injective f := by
  classical
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨hs, _⟩ i j hij
    let e : LabelMatching f f := ⟨Equiv.swap i j, fun a => by
      by_cases hai : a = i
      · subst a; simpa using hij
      by_cases haj : a = j
      · subst a; simpa using hij.symm
      rw [Equiv.swap_apply_of_ne_of_ne hai haj]⟩
    let id : LabelMatching f f := ⟨Equiv.refl I, fun _ => rfl⟩
    have he := congrArg (fun p : LabelMatching f f => p.val i) (hs.elim e id)
    simpa [e, id] using he.symm
  · intro hf
    refine ⟨⟨fun e e' => ?_⟩, ⟨⟨Equiv.refl I, fun _ => rfl⟩⟩⟩
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact hf ((e.property i).symm.trans (e'.property i))

/-- Every permutation of a constant family preserves its labels.

Reference: Carmon2023, Propositions 3.2–3.4 (parabolic-induction
construction and basic
identities), and Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4,
section on parabolic induction.
-/
theorem card_labelMatching_self_of_constant {I C : Type*} [Fintype I]
    (f : I → C) (hf : ∀ i j, f i = f j) :
    Nat.card (LabelMatching f f) = (Fintype.card I).factorial := by
  classical
  let e : LabelMatching f f ≃ Equiv.Perm I :=
    { toFun := Subtype.val
      invFun := fun p => ⟨p, fun i => hf i (p i)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm]

variable {F k : Type*} [Field F] [Finite F] [Field k] [CharZero k] [IsAlgClosed k]
  {n : ℕ} {μ ν : Composition n}
  {V : Fin μ.length → Type*} {W : Fin ν.length → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, Module.Finite k (V i)]
  [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)] [∀ j, Module.Finite k (W j)]

/-- The multiset of isomorphism classes of the inducing irreducible factors. -/
def inducingClasses
    (π : ∀ i, Representation k (GeneralLinear (μ.blocksFun i) F) (V i))
    [∀ i, Representation.IsIrreducible (π i)] : Multiset (GeneralLinearIrreducible F k) :=
  familyMultiset (fun i => generalLinearIrreducibleClass (π i))

/-- Corollary 3.19, expressed for any family of equivalent cuspidal irreducibles.

Reference: Carmon2023, Propositions 3.2–3.4 (parabolic-induction
construction and basic
identities), and Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4,
section on parabolic induction.
-/
theorem finrank_cuspidal_power
    (π : ∀ i, Representation k (GeneralLinear (μ.blocksFun i) F) (V i))
    [∀ i, Representation.IsIrreducible (π i)]
    (hπ : ∀ i, IsCuspidal (π i))
    (hconst : ∀ i j, generalLinearIrreducibleClass (π i) = generalLinearIrreducibleClass (π j)) :
    Module.finrank k ((parabolicProduct μ π).IntertwiningMap (parabolicProduct μ π)) =
      μ.length.factorial := by
  rw [finrank_cuspidal_products_eq_card_labelMatching π π hπ hπ,
    card_labelMatching_self_of_constant _ hconst, Fintype.card_fin]

/-- Corollary 3.20: a product of cuspidal irreducibles is irreducible exactly when
its factors are pairwise inequivalent, taking their degrees into account.

Reference: Carmon2023, Chapter 3; Math738Lectures; Moshe2008, §4.1.
-/
theorem cuspidal_product_irreducible_iff
    (π : ∀ i, Representation k (GeneralLinear (μ.blocksFun i) F) (V i))
    [∀ i, Representation.IsIrreducible (π i)] (hπ : ∀ i, IsCuspidal (π i)) :
    Representation.IsIrreducible (parabolicProduct μ π) ↔
      Function.Injective (fun i => generalLinearIrreducibleClass (π i)) := by
  rw [irreducible_iff_finrank_end_eq_one,
    finrank_cuspidal_products_eq_card_labelMatching π π hπ hπ,
    card_labelMatching_self_eq_one_iff]

/-- Corollary 3.21: different cuspidal multisets have zero intertwining dimension.

Reference: Carmon2023, Propositions 3.2–3.4 (parabolic-induction
construction and basic
identities), and Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4,
section on parabolic induction.
-/
theorem finrank_cuspidal_products_eq_zero_of_multiset_ne
    (π : ∀ i, Representation k (GeneralLinear (μ.blocksFun i) F) (V i))
    (τ : ∀ j, Representation k (GeneralLinear (ν.blocksFun j) F) (W j))
    [∀ i, Representation.IsIrreducible (π i)] [∀ j, Representation.IsIrreducible (τ j)]
    (hπ : ∀ i, IsCuspidal (π i)) (hτ : ∀ j, IsCuspidal (τ j))
    (hne : inducingClasses π ≠ inducingClasses τ) :
    Module.finrank k ((parabolicProduct μ π).IntertwiningMap (parabolicProduct ν τ)) = 0 := by
  rw [finrank_cuspidal_products_eq_card_labelMatching π τ hπ hτ]
  let : IsEmpty (LabelMatching (fun i => generalLinearIrreducibleClass (π i))
      (fun j => generalLinearIrreducibleClass (τ j))) :=
    ⟨fun e => hne e.multiset_eq⟩
  exact Nat.card_of_isEmpty

/-- Corollary 3.21 as an assertion about all equivariant linear maps.

Reference: Carmon2023, Propositions 3.2–3.4 (parabolic-induction
construction and basic
identities), and Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4,
section on parabolic induction.
-/
theorem cuspidal_intertwiner_eq_zero_of_multiset_ne
    (π : ∀ i, Representation k (GeneralLinear (μ.blocksFun i) F) (V i))
    (τ : ∀ j, Representation k (GeneralLinear (ν.blocksFun j) F) (W j))
    [∀ i, Representation.IsIrreducible (π i)] [∀ j, Representation.IsIrreducible (τ j)]
    (hπ : ∀ i, IsCuspidal (π i)) (hτ : ∀ j, IsCuspidal (τ j))
    (hne : inducingClasses π ≠ inducingClasses τ)
    (A : (parabolicProduct μ π).IntertwiningMap (parabolicProduct ν τ)) : A = 0 := by
  let := (Module.finrank_zero_iff (R := k)
    (M := (parabolicProduct μ π).IntertwiningMap (parabolicProduct ν τ))).mp
      (finrank_cuspidal_products_eq_zero_of_multiset_ne π τ hπ hτ hne)
  exact Subsingleton.elim _ _

end FiniteGeneralLinear
