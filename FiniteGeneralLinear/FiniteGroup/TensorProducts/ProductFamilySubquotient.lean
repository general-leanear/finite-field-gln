module

public import FiniteGeneralLinear.FiniteGroup.Constituents.SubquotientExact
public import FiniteGeneralLinear.FiniteGroup.Constituents.SubrepresentationFunctors

/-!
# Irreducible subquotients of finite products

A product of representations carries the componentwise action. Splitting
off one factor and applying the exact-sequence criterion shows that every
irreducible subquotient of a finite product occurs in one factor. This is
valid in modular characteristic and is used to isolate one Mackey orbit.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

universe u v w

variable {k G : Type*} [Field k] [Group G]
variable {I : Type u} {M : I → Type v} [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]

/-- The componentwise action on a dependent product of representations. -/
def productFamilyRepresentation (ρ : ∀ i, Representation k G (M i)) :
    Representation k G (∀ i, M i) where
  toFun g := {
    toFun := fun v i => ρ i g (v i)
    map_add' := fun v w => by funext i; exact map_add (ρ i g) (v i) (w i)
    map_smul' := fun c v => by funext i; exact map_smul (ρ i g) c (v i) }
  map_one' := by
    apply LinearMap.ext
    intro v
    funext i
    change ρ i 1 (v i) = v i
    rw [(ρ i).map_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    funext i
    change ρ i (g * h) (v i) = ρ i g (ρ i h (v i))
    rw [(ρ i).map_mul]
    rfl

/-- Split one coordinate from a dependent product as a linear equivalence. -/
def productFamilySplitLinear [DecidableEq I] (i : I) :
    (∀ j, M j) ≃ₗ[k] (M i × ∀ j : {j // j ≠ i}, M j) where
  __ := Equiv.piSplitAt i M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Splitting a coordinate gives an equivalence of product representations. -/
def productFamilySplitEquiv [DecidableEq I] (ρ : ∀ i, Representation k G (M i)) (i : I) :
    (productFamilyRepresentation ρ).Equiv
      ((ρ i).prod (productFamilyRepresentation (fun j : {j // j ≠ i} => ρ j))) := by
  refine Representation.Equiv.mk (productFamilySplitLinear i) ?_
  intro g
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · rfl
  · funext j
    rfl

variable {R : Type w} [AddCommGroup R] [Module k R]
  (π : Representation k G R) [Representation.IsIrreducible π]

/-- An irreducible subquotient of a finite product is a subquotient of one
of the factors. In particular, the empty product has no irreducible
subquotients. -/
theorem irreducible_subquotient_productFamily [Finite I]
    (ρ : ∀ i, Representation k G (M i)) (hπ : IsSubquotient π (productFamilyRepresentation ρ)) :
    ∃ i, IsSubquotient π (ρ i) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  have main (n : ℕ) : ∀ {J : Type u} (M' : J → Type v)
      [∀ j, AddCommGroup (M' j)] [∀ j, Module k (M' j)] [Fintype J]
      (ρ' : ∀ j, Representation k G (M' j)), Fintype.card J = n →
        IsSubquotient π (productFamilyRepresentation ρ') → ∃ j, IsSubquotient π (ρ' j) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro J M' _ _ _ ρ' hn h
      by_cases hJ : Nonempty J
      · let j := Classical.choice hJ
        let ρtail : ∀ i : {i // i ≠ j}, Representation k G (M' i) := fun i => ρ' i
        let e := productFamilySplitEquiv ρ' j
        have hs : IsSubquotient π ((ρ' j).prod (productFamilyRepresentation ρtail)) :=
          h.trans (IsSubrepresentation.of_equiv e).isSubquotient
        rcases irreducible_subquotient_prod π (ρ' j) (productFamilyRepresentation ρtail) hs with
          hj | htail
        · exact ⟨j, hj⟩
        · have hlt : Fintype.card {i // i ≠ j} < Fintype.card J := by
            apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
            intro hsurj
            obtain ⟨i, hi⟩ := hsurj j
            exact i.property hi
          have hlt' : Fintype.card {i // i ≠ j} < n := by simpa only [hn] using hlt
          obtain ⟨i, hi⟩ := ih _ hlt' (fun i : {i // i ≠ j} => M' i) ρtail rfl htail
          exact ⟨i.val, hi⟩
      · let : IsEmpty J := not_nonempty_iff.mp hJ
        obtain ⟨S, q, hq⟩ := h
        let : Subsingleton (∀ j, M' j) := ⟨fun a b => funext fun j => isEmptyElim j⟩
        let : Subsingleton S.toSubmodule := inferInstance
        let : Subsingleton R := hq.subsingleton
        exact ((not_nontrivial_iff_subsingleton.mpr inferInstance) (irreducible_nontrivial π)).elim
  exact main (Fintype.card I) M ρ rfl hπ

end FiniteGeneralLinear
