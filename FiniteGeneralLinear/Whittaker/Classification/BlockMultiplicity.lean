module

public import FiniteGeneralLinear.Whittaker.Classification.ParabolicMultiplicity
public import FiniteGeneralLinear.ParabolicInduction.Products.NormalizedInduction
public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterRestriction
public import FiniteGeneralLinear.FiniteGroup.Induction.InductionDimension

/-! # Whittaker multiplicity for coordinate blocks, including empty blocks

The rows and columns in the tabular multiplicity formula have zero-sized
cells. Normalization reduces their Whittaker multiplicity to the positive
composition theorem, and the omitted irreducible degree-zero factors each
contribute one.

## References

- Math738Lectures, §“Whittaker vectors and parabolic induction,” Corollary 6.12; related root
  subgroup argument: Carmon2023, §4.1.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F V : Type*} [Field F] [AddCommGroup V] [Module ℂ V]

theorem vectors_degree_zero (π : Representation ℂ (GeneralLinear 0 F) V)
    (ψ : AddChar F ℂ) : vectors π ψ = ⊤ := by
  apply top_unique
  intro v _
  apply (mem_characterSpace _ _ _).mpr
  intro u
  rw [Subsingleton.elim u 1, map_one, map_one, Units.val_one, one_smul]
  rfl

theorem finrank_vectors_degree_transport {m n : ℕ} (h : m = n)
    (π : Representation ℂ (GeneralLinear n F) V) (ψ : AddChar F ℂ) :
    Module.finrank ℂ (vectors (π.comp (generalLinearCongr h).toMonoidHom) ψ) =
      Module.finrank ℂ (vectors π ψ) := by
  subst n
  rfl

theorem finrank_vectors_degree_zero [Module.Finite ℂ V]
    (π : Representation ℂ (GeneralLinear 0 F) V) [Representation.IsIrreducible π]
    (ψ : AddChar F ℂ) : Module.finrank ℂ (vectors π ψ) = 1 := by
  rw [vectors_degree_zero, finrank_top]
  let : IsMulCommutative (GeneralLinear 0 F) :=
    IsMulCommutative.of_comm (fun _ _ => Subsingleton.elim _ _)
  exact Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative π

theorem finrank_vectors_of_degree_eq_zero [Module.Finite ℂ V] {n : ℕ}
    (π : Representation ℂ (GeneralLinear n F) V) [Representation.IsIrreducible π]
    (hn : n = 0) (ψ : AddChar F ℂ) : Module.finrank ℂ (vectors π ψ) = 1 := by
  subst n
  exact finrank_vectors_degree_zero π ψ

/-- Transport the Gelfand–Graev representation across an equality of ambient degrees. -/
def gelfandGraevDegreeEquiv {m n : ℕ} (h : m = n) (ψ : AddChar F ℂ) :
    Representation.Equiv
      ((gelfandGraev (n := n) ψ).comp (generalLinearCongr h).toMonoidHom)
      (gelfandGraev (n := m) ψ) := by
  subst n
  exact Representation.Equiv.refl _

theorem finrank_gelfandGraev_space_degree_zero [Finite F] (ψ : AddChar F ℂ) :
    Module.finrank ℂ (InducedSpace (upperUnipotent (F := F) 0)
      (characterRepresentation (character ψ))) = 1 := by
  rw [finrank_induced]
  simp only [Module.finrank_self, mul_one]
  apply Subgroup.index_eq_one.mpr
  apply top_unique
  intro g _
  rw [Subsingleton.elim g 1]
  exact Subgroup.one_mem _

theorem finrank_gelfandGraev_space_of_degree_eq_zero [Finite F] {n : ℕ} (hn : n = 0)
    (ψ : AddChar F ℂ) :
    Module.finrank ℂ (InducedSpace (upperUnipotent (F := F) n)
      (characterRepresentation (character ψ))) = 1 := by
  subst n
  exact finrank_gelfandGraev_space_degree_zero ψ

variable [Finite F] {n : ℕ} (D : BlockDecomposition n)
  {W : Fin D.length → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  [∀ i, Module.Finite ℂ (W i)]
  (τ : ∀ i, Representation ℂ (GeneralLinear (D.size i) F) (W i))
  [∀ i, Representation.IsIrreducible (τ i)]

theorem finrank_vectors_blockInduction (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) :
    Module.finrank ℂ (vectors (D.induction (externalTensorFamily τ)) ψ) =
      ∏ i, Module.finrank ℂ (vectors (τ i) ψ) := by
  classical
  let N := D.normalization
  have he := finrank_characterSpace_character_congr (upperUnipotent (F := F) n).subtype
    (D.induction (externalTensorFamily τ)) (character ψ) _
    (Representation.char_iso (N.productInductionEquiv τ))
  change Module.finrank ℂ (vectors (D.induction (externalTensorFamily τ)) ψ) =
    Module.finrank ℂ (vectors (parabolicProduct N.composition (N.factors τ)) ψ) at he
  rw [he, finrank_vectors_parabolicProduct N.composition (N.factors τ) ψ hψ]
  dsimp only [BlockDecomposition.Normalization.factors]
  conv_lhs =>
    arg 2
    intro i
    erw [finrank_vectors_degree_transport]
  have hz (j : Fin D.length) (hj : ¬ 0 < D.size j) :
      Module.finrank ℂ (vectors (τ j) ψ) = 1 := by
    have hd : D.size j = 0 := by omega
    exact finrank_vectors_of_degree_eq_zero (τ j) hd ψ
  calc
    ∏ i, Module.finrank ℂ (vectors (τ (N.label i)) ψ) =
        ∏ j : {j // 0 < D.size j}, Module.finrank ℂ (vectors (τ j.val) ψ) :=
      Equiv.prod_comp N.positiveLabels
        (fun j : {j // 0 < D.size j} => Module.finrank ℂ (vectors (τ j.val) ψ))
    _ = ∏ j ∈ Finset.univ.filter (fun j => 0 < D.size j),
        Module.finrank ℂ (vectors (τ j) ψ) :=
      (Finset.prod_subtype (Finset.univ.filter (fun j : Fin D.length => 0 < D.size j))
        (by intro j; simp) (fun j => Module.finrank ℂ (vectors (τ j) ψ))).symm
    _ = ∏ j, Module.finrank ℂ (vectors (τ j) ψ) := by
      apply Finset.prod_filter_of_ne
      intro j _ hn
      by_contra h
      exact hn (hz j h)

end FiniteGeneralLinear.Whittaker
