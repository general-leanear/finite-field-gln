module

public import FiniteGeneralLinear.ParabolicInduction.Products.Duality
public import FiniteGeneralLinear.ParabolicInduction.Support.CuspidalSupportProduct
public import FiniteGeneralLinear.FiniteGroup.Duality.DualSubrepresentations

/-! # Contragredients and cuspidal support

Taking the contragredient replaces each cuspidal class by its dual.

## References

- Carmon2023, Theorem 3.18, Proposition 3.22, Definition 3.23 and
Corollaries 3.25–3.27 (cuspidal
  supports and homogeneous factorization); Math738Lectures, Chapter 4, section on cuspidal
  representations.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F K : Type*} [Field F] [Finite F] [Field K] [CharZero K] [IsAlgClosed K]

/-- Contragredience as an involutive permutation of degree-labelled irreducible general-linear
characters. -/
def dualClass : Equiv.Perm (GeneralLinearIrreducible F K) :=
  Equiv.sigmaCongrRight (fun _ => IrreducibleCharacter.dualEquiv)

omit [Finite F] [CharZero K] [IsAlgClosed K] in
@[simp] theorem dualClass_apply (χ : GeneralLinearIrreducible F K) :
    dualClass χ = ⟨χ.1, χ.2.dual⟩ := rfl

omit [Finite F] [CharZero K] [IsAlgClosed K] in
theorem dualClass_dualClass (χ : GeneralLinearIrreducible F K) :
    dualClass (dualClass χ) = χ := by
  obtain ⟨n, χ⟩ := χ
  simp

omit [Finite F] [CharZero K] [IsAlgClosed K] in
theorem disjoint_dualClass_map (s t : Multiset (GeneralLinearIrreducible F K)) :
    Disjoint (s.map dualClass) t ↔ Disjoint s (t.map dualClass) := by
  constructor
  · intro hd
    apply Multiset.disjoint_left.mpr
    intro χ hχ hmem
    obtain ⟨η, hη, he⟩ := Multiset.mem_map.mp hmem
    have he' : dualClass χ = η := by rw [← he, dualClass_dualClass]
    apply Multiset.disjoint_left.mp hd (Multiset.mem_map.mpr ⟨χ, hχ, he'⟩) hη
  · intro hd
    apply Multiset.disjoint_left.mpr
    intro χ hχ hmem
    obtain ⟨η, hη, rfl⟩ := Multiset.mem_map.mp hχ
    exact Multiset.disjoint_left.mp hd hη
      (Multiset.mem_map.mpr ⟨dualClass η, hmem, dualClass_dualClass η⟩)

theorem CuspidalData.classes_dual {n : ℕ} (D : CuspidalData F K n) :
    D.dual.classes = D.classes.map dualClass := by
  rw [D.dual.classes_eq_raw, D.classes_eq_raw]
  simp only [familyMultiset, Multiset.map_map, Function.comp_def]
  rfl

theorem cuspidalSupport_dual {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (ρ : Representation K (GeneralLinear n F) V) [Representation.IsIrreducible ρ] :
    letI := dual_irreducible ρ
    cuspidalSupport ρ.dual = (cuspidalSupport ρ).map dualClass := by
  let := dual_irreducible ρ
  obtain ⟨D, hD⟩ := exists_cuspidal_inducing_data ρ
  have he : D.dual.Supports ρ.dual :=
    hD.dual.trans (IsSubrepresentation.of_equiv D.dualInductionEquiv)
  rw [cuspidalSupport_eq ρ.dual D.dual he, CuspidalData.classes_dual,
    cuspidalSupport_eq ρ D hD]

theorem cuspidalSupport_irreducibleDual {n : ℕ}
    (τ : IrreducibleCharacter K (GeneralLinear n F)) :
    cuspidalSupport τ.dual.representation =
      (cuspidalSupport τ.representation).map dualClass := by
  let := dual_irreducible τ.representation
  rw [cuspidalSupport_equiv τ.dualRepresentationEquiv]
  exact cuspidalSupport_dual τ.representation

end FiniteGeneralLinear
