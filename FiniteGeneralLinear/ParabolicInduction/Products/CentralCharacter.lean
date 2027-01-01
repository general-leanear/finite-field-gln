module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.BlockDecomposition
public import FiniteGeneralLinear.FiniteGroup.Representations.CentralCharacterTransport
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorProduct
public import FiniteGeneralLinear.Whittaker.Models.Bessel

/-! # Central characters under parabolic induction

Every irreducible constituent has the product central character, for any
ordered family of blocks, including empty blocks.

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.BlockDecomposition

open scoped TensorProduct

variable {F : Type*} [Field F] {n : ℕ} (D : BlockDecomposition n)

/-- Embedding the same scalar in every Levi block gives the scalar matrix in the full group. -/
theorem embedding_scalar (z : Fˣ) :
    D.embedding (fun i => Matrix.GeneralLinearGroup.scalar (Fin (D.size i)) z) =
      Matrix.GeneralLinearGroup.scalar (Fin n) z := by
  classical
  apply Units.ext
  ext x y
  obtain ⟨⟨i, a⟩, rfl⟩ := D.coordinates.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := D.coordinates.surjective y
  rw [D.embedding_apply]
  by_cases hij : i = j
  · subst j
    simp [Matrix.blockDiagonal'_apply_eq, Matrix.GeneralLinearGroup.scalar,
      Matrix.diagonal_apply, D.coordinates.injective.eq_iff]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij]
    simp [Matrix.GeneralLinearGroup.scalar,
      D.coordinates.injective.eq_iff, hij]

variable {V : Fin D.length → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, Module.Finite ℂ (V i)]
  (π : ∀ i, Representation ℂ (GeneralLinear (D.size i) F) (V i))
  [∀ i, Representation.IsIrreducible (π i)]

/-- The center acts on the entire induced representation by the product
of the inducing central characters.
-/
theorem induction_scalar (z : Fˣ) :
    D.induction (externalTensorFamily π) (Matrix.GeneralLinearGroup.scalar (Fin n) z) =
      (∏ i, (Whittaker.centralCharacter (π i) z : ℂ)) • 1 := by
  classical
  have ht : externalTensorFamily π
      (fun i => Matrix.GeneralLinearGroup.scalar (Fin (D.size i)) z) =
        (∏ i, (Whittaker.centralCharacter (π i) z : ℂ)) • 1 := by
    change PiTensorProduct.map _ = _
    simp_rw [centralCharacterAlong_action (π _) _ Matrix.GeneralLinearGroup.scalar_commute]
    exact ((PiTensorProduct.mapMultilinear ℂ V V).map_smul_univ
      (fun i => (Whittaker.centralCharacter (π i) z : ℂ)) (fun _ => 1)).trans
        (congrArg ((∏ i, (Whittaker.centralCharacter (π i) z : ℂ)) • ·)
          PiTensorProduct.map_one)
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext g
  change f.val (g * Matrix.GeneralLinearGroup.scalar (Fin n) z) = _
  rw [← Matrix.GeneralLinearGroup.scalar_commute, ← D.embedding_scalar z]
  have he := f.property
    (D.sectionHom (fun i => Matrix.GeneralLinearGroup.scalar (Fin (D.size i)) z)) g
  change f.val (D.embedding _ * g) =
    externalTensorFamily π (D.projection (D.sectionHom _)) (f.val g) at he
  rw [D.projection_section, ht] at he
  exact he

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
  (ρ : Representation ℂ (GeneralLinear n F) W) [Representation.IsIrreducible ρ]

/-- All irreducible parabolic constituents have the same central character. -/
theorem centralCharacter_of_constituent
    (hρ : IsSubrepresentation ρ (D.induction (externalTensorFamily π))) :
    Whittaker.centralCharacter ρ = ∏ i, Whittaker.centralCharacter (π i) := by
  classical
  apply centralCharacterAlong_eq_of_subrepresentation ρ
    (D.induction (externalTensorFamily π)) (Matrix.GeneralLinearGroup.scalar (Fin n))
    Matrix.GeneralLinearGroup.scalar_commute hρ
  intro z
  simpa using
    D.induction_scalar π z

end FiniteGeneralLinear.BlockDecomposition
