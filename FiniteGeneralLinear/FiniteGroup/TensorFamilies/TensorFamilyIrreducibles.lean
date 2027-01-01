module

public import FiniteGeneralLinear.FiniteGroup.TensorProducts.ProductIrreducibles
public import FiniteGeneralLinear.FiniteGroup.Characters.IrreducibleCharacters
public import FiniteGeneralLinear.FiniteGroup.Characters.CharacterEquivalence
public import FiniteGeneralLinear.FiniteGroup.TensorFamilies.TensorFamilyCharacters

/-!
# Irreducible characters of finite products

Every irreducible of a finite product of finite groups is an external tensor
product, uniquely up to equivalence of each factor. The empty product is included.

## References

- Carmon2023, Theorem 3.15 (irreducible representations of product
Levi groups).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped BigOperators TensorProduct

/-- Mathlib's head-tail equivalence for tuples, as a group isomorphism. -/
def piFinSuccGroup {r : ℕ} (G : Fin (r + 1) → Type*) [∀ i, Group (G i)] :
    (G 0 × (∀ i : Fin r, G i.succ)) ≃* (∀ i, G i) where
  __ := Fin.consEquiv G
  map_mul' x y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

/-- Every irreducible character of a finite product factors into irreducible characters. -/
theorem irreducible_finPi_character {r : ℕ} (G : Fin r → Type*) [∀ i, Group (G i)]
    [∀ i, Finite (G i)] {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (ρ : Representation k (∀ i, G i) V) [Representation.IsIrreducible ρ] :
    ∃ χ : ∀ i, IrreducibleCharacter k (G i),
      ∀ g, ρ.character g = ∏ i, (χ i).val (g i) := by
  induction r generalizing V with
  | zero =>
    refine ⟨fun i => Fin.elim0 i, fun g => ?_⟩
    let : IsMulCommutative (∀ i : Fin 0, G i) :=
      IsMulCommutative.of_comm (fun _ _ => Subsingleton.elim _ _)
    rw [Subsingleton.elim g 1, Representation.char_one,
      Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative ρ]
    simp
  | succ r ih =>
    let e := piFinSuccGroup G
    let ρ' : Representation k (G 0 × (∀ i : Fin r, G i.succ)) V := ρ.comp e.toMonoidHom
    let : Representation.IsIrreducible ρ' :=
      (irreducible_comp_groupEquiv_iff e ρ).mp inferInstance
    obtain ⟨S, T, hS, hT, ⟨f⟩⟩ := product_irreducible_classification ρ'
    let := hS
    let := hT
    obtain ⟨χ, hχ⟩ := ih (fun i => G i.succ) T.toRepresentation
    refine ⟨Fin.cons (IrreducibleCharacter.ofRepresentation S.toRepresentation) χ, fun g => ?_⟩
    have hf := congrFun (Representation.char_iso f) (e.symm g)
    change (externalTensor S.toRepresentation T.toRepresentation).character
      (g 0, fun i => g i.succ) = ρ.character (e (e.symm g)) at hf
    rw [e.apply_symm_apply, externalTensor_character, hχ] at hf
    rw [Fin.prod_univ_succ]
    exact hf.symm

namespace IrreducibleCharacter

variable {r : ℕ} {G : Fin r → Type*} [∀ i, Group (G i)] [∀ i, Finite (G i)]

/-- Assemble irreducible characters of the factors into one character of the product. -/
def tensorFamily (χ : ∀ i, IrreducibleCharacter k (G i)) :
    IrreducibleCharacter k (∀ i, G i) := by
  let := externalTensorFamily_irreducible (fun i => (χ i).representation)
  exact ofRepresentation (externalTensorFamily (fun i => (χ i).representation))

omit [CharZero k] [∀ i, Finite (G i)] in
@[simp]
theorem tensorFamily_val (χ : ∀ i, IrreducibleCharacter k (G i)) (g : ∀ i, G i) :
    (tensorFamily χ).val g = ∏ i, (χ i).val (g i) := by
  change (externalTensorFamily (fun i => (χ i).representation)).character g = _
  simp only [externalTensorFamily_character, representation_character]

theorem tensorFamily_surjective :
    Function.Surjective (tensorFamily (k := k) (G := G)) := by
  intro ψ
  obtain ⟨χ, hχ⟩ := irreducible_finPi_character G ψ.representation
  refine ⟨χ, Subtype.ext (funext (fun g => ?_))⟩
  rw [tensorFamily_val, ← hχ, representation_character]

theorem tensorFamily_injective :
    Function.Injective (tensorFamily (k := k) (G := G)) := by
  classical
  intro χ ψ h
  let ρ := externalTensorFamily (fun i => (χ i).representation)
  let σ := externalTensorFamily (fun i => (ψ i).representation)
  let := externalTensorFamily_irreducible (fun i => (χ i).representation)
  let := externalTensorFamily_irreducible (fun i => (ψ i).representation)
  have hchar : ρ.character = σ.character := congrArg Subtype.val h
  have he := (irreducible_equiv_iff_character_eq ρ σ).mpr hchar
  have hd : Module.finrank k (ρ.IntertwiningMap σ) = 1 := by
    rw [finrank_intertwining_irreducible, ite_eq_left he]
  change Module.finrank k ((externalTensorFamily (fun i => (χ i).representation)).IntertwiningMap
    (externalTensorFamily (fun i => (ψ i).representation))) = 1 at hd
  rw [finrank_externalTensorFamily_intertwining, Finset.prod_eq_one_iff] at hd
  funext i
  have hi := hd i (Finset.mem_univ i)
  rw [finrank_intertwining_irreducible, representation_equiv_iff] at hi
  split_ifs at hi with heq
  · exact heq

/-- Irreducibles of a finite product are indexed by families of irreducibles of its factors. -/
def tensorFamilyEquiv : (∀ i, IrreducibleCharacter k (G i)) ≃ IrreducibleCharacter k (∀ i, G i) :=
  Equiv.ofBijective tensorFamily ⟨tensorFamily_injective, tensorFamily_surjective⟩

@[simp]
theorem tensorFamilyEquiv_val (χ : ∀ i, IrreducibleCharacter k (G i)) (g : ∀ i, G i) :
    (tensorFamilyEquiv χ).val g = ∏ i, (χ i).val (g i) := tensorFamily_val χ g

/-- The two-index version used for the cells of a parameter matrix. -/
def tensorMatrixEquiv {s : ℕ} {H : Fin r → Fin s → Type*}
    [∀ i j, Group (H i j)] [∀ i j, Finite (H i j)] :
    (∀ i j, IrreducibleCharacter k (H i j)) ≃ IrreducibleCharacter k (∀ i j, H i j) :=
  (Equiv.piCongrRight (fun _ => tensorFamilyEquiv)).trans tensorFamilyEquiv

@[simp]
theorem tensorMatrixEquiv_val {s : ℕ} {H : Fin r → Fin s → Type*}
    [∀ i j, Group (H i j)] [∀ i j, Finite (H i j)]
    (χ : ∀ i j, IrreducibleCharacter k (H i j)) (g : ∀ i j, H i j) :
    (tensorMatrixEquiv χ).val g = ∏ i, ∏ j, (χ i j).val (g i j) := by
  simp [tensorMatrixEquiv]

end IrreducibleCharacter

/-- Multiplicities of external tensor products factor, including zero-dimensional factors. -/
theorem multiplicity_tensorFamily {r : ℕ} {G V : Fin r → Type*}
    [∀ i, Group (G i)] [∀ i, Finite (G i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, Module.Finite k (V i)]
    (χ : ∀ i, IrreducibleCharacter k (G i)) (ρ : ∀ i, Representation k (G i) (V i)) :
    multiplicity (IrreducibleCharacter.tensorFamily χ) (externalTensorFamily ρ) =
      ∏ i, multiplicity (χ i) (ρ i) := by
  have hc : (IrreducibleCharacter.tensorFamily χ).representation.character =
      (externalTensorFamily (fun i => (χ i).representation)).character := by
    funext g
    simp only [IrreducibleCharacter.representation_character,
      IrreducibleCharacter.tensorFamily_val, externalTensorFamily_character]
  unfold multiplicity
  rw [finrank_intertwining_character_congr_left _ _ _ hc,
    finrank_externalTensorFamily_intertwining]

end FiniteGeneralLinear
