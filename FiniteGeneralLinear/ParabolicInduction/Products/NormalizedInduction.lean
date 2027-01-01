module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.BlockNormalization
public import FiniteGeneralLinear.ParabolicInduction.Blocks.GeneralLinearCongr
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TrivialFactors
public import FiniteGeneralLinear.FiniteGroup.Induction.InductionConjugation
public import FiniteGeneralLinear.FiniteGroup.TensorFamilies.TensorFamilyCharacters
public import FiniteGeneralLinear.FiniteGroup.Characters.CharacterEquivalence

/-!
# Normalizing parabolic induction

Deleting empty blocks and changing from specified block coordinates to standard
coordinates preserves the induced ambient representation.

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.BlockDecomposition.Normalization

variable {n : ℕ} {D : BlockDecomposition n} (N : D.Normalization)

/-- The positive composition labels enumerate precisely the nonempty original blocks. -/
abbrev positiveLabels : Fin N.composition.length ≃ {j // 0 < D.size j} :=
  Equiv.ofBijective
    (fun i => ⟨N.label i, by rw [← N.size_eq]; exact N.composition.one_le_blocksFun i⟩)
    ⟨fun _ _ h => N.label.injective (congrArg Subtype.val h), by
      rintro ⟨j, hj⟩
      obtain ⟨i, rfl⟩ := N.covers j hj
      exact ⟨i, rfl⟩⟩

variable {F : Type*} [Field F]

theorem emptyBlock_subsingleton (i : Fin D.length) (hi : ¬ 0 < D.size i) :
    Subsingleton (GeneralLinear (D.size i) F) := by
  have h : D.size i = 0 := Nat.eq_zero_of_not_pos hi
  rw [h]
  infer_instance

/-- The normalized Levi, with the empty trivial groups deleted. -/
def leviEquiv : LeviGroup (F := F) N.composition ≃* D.Levi (F := F) :=
  (MulEquiv.piCongrRight (fun i => generalLinearCongr (N.size_eq i))).trans
    ((piGroupReindex (fun j : {j // 0 < D.size j} => GeneralLinear (D.size j.val) F)
      N.positiveLabels).trans
      (piSubtypeGroupEquiv (fun j => GeneralLinear (D.size j) F)
        (fun j => 0 < D.size j) (emptyBlock_subsingleton (F := F))).symm)

@[simp]
theorem leviEquiv_apply (l : LeviGroup (F := F) N.composition) (i) :
    N.leviEquiv l (N.label i) = generalLinearCongr (N.size_eq i) (l i) := by
  change (piSubtypeGroupEquiv (fun j => GeneralLinear (D.size j) F)
    (fun j => 0 < D.size j) (emptyBlock_subsingleton (F := F))).symm
    (piGroupReindex _ N.positiveLabels
      (fun i => generalLinearCongr (N.size_eq i) (l i))) (N.positiveLabels i).val = _
  erw [piSubtypeGroupEquiv_symm_apply, piGroupReindex_apply]

/-- The normalized Levi action at an identified original label, retaining
the resulting equality of block dimensions explicitly. -/
theorem leviEquiv_apply_of_label_eq (l : LeviGroup (F := F) N.composition)
    (i : Fin N.composition.length) (j : Fin D.length) (h : N.label i = j) :
    N.leviEquiv l j = generalLinearCongr ((N.size_eq i).trans (congrArg D.size h)) (l i) := by
  subst j
  exact N.leviEquiv_apply l i

/-- The parabolic conjugacy and the Levi normalization respect diagonal projection. -/
theorem projection_parabolicEquiv (g : FiniteGeneralLinear.parabolic (F := F) N.composition) :
    D.projection (N.parabolicEquiv g) = N.leviEquiv (leviProjection N.composition g) := by
  funext j
  apply Units.ext
  ext a b
  obtain ⟨i, rfl⟩ := N.covers j (Nat.zero_lt_of_lt a.isLt)
  rw [N.leviEquiv_apply]
  let a' := Fin.cast (N.size_eq i).symm a
  let b' := Fin.cast (N.size_eq i).symm b
  have ha : Fin.cast (N.size_eq i) a' = a := by simp [a']
  have hb : Fin.cast (N.size_eq i) b' = b := by simp [b']
  change (N.conjugation g.val).val (D.coordinates ⟨N.label i, a⟩)
    (D.coordinates ⟨N.label i, b⟩) = _
  rw [← ha, ← hb, ← N.permutation_embedding, ← N.permutation_embedding,
    N.conjugation_entry, generalLinearCongr_apply]
  rfl

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Parabolic induction is unchanged by deleting empty blocks and normalizing coordinates. -/
def inductionEquiv (σ : Representation k (D.Levi (F := F)) V) :
    Representation.Equiv (D.induction σ)
      (parabolicInduction N.composition (σ.comp N.leviEquiv.toMonoidHom)) := by
  let τ := (σ.comp D.projection).comp N.parabolicEquiv.toMonoidHom
  have hτ : τ = (σ.comp N.leviEquiv.toMonoidHom).comp (leviProjection N.composition) := by
    apply MonoidHom.ext
    intro g
    change σ (D.projection (N.parabolicEquiv g)) = σ (N.leviEquiv (leviProjection N.composition g))
    rw [N.projection_parabolicEquiv]
  let e := coindDomainEquiv N.parabolicEquiv D.parabolic.subtype (σ.comp D.projection)
  let f := coindConjugation (FiniteGeneralLinear.parabolic N.composition).subtype
    (permutationMatrix N.permutation) τ
  let t : Representation.Equiv τ
      ((σ.comp N.leviEquiv.toMonoidHom).comp (leviProjection N.composition)) := by
    rw [hτ]
    exact Representation.Equiv.refl _
  exact e.trans (f.trans (coindEquiv (FiniteGeneralLinear.parabolic N.composition).subtype t))

variable {W : Fin D.length → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)]

/-- The nonempty inducing factors, indexed by the normalized composition. -/
def factors (π : ∀ j, Representation k (GeneralLinear (D.size j) F) (W j))
    (i : Fin N.composition.length) :
    Representation k (GeneralLinear (N.composition.blocksFun i) F) (W (N.label i)) :=
  (π (N.label i)).comp (generalLinearCongr (N.size_eq i)).toMonoidHom

variable [Finite F] [CharZero k] [IsAlgClosed k] [∀ j, Module.Finite k (W j)]

/-- One-dimensional degree-zero factors disappear from the tensor product. -/
def tensorEquivOfZeroBlocks (π : ∀ j, Representation k (GeneralLinear (D.size j) F) (W j))
    (hzero : ∀ j, D.size j = 0 → Module.finrank k (W j) = 1) :
    Representation.Equiv ((externalTensorFamily π).comp N.leviEquiv.toMonoidHom)
      (externalTensorFamily (N.factors π)) := by
  classical
  apply Classical.choice
  apply (representation_equiv_iff_character_eq _ _).mpr
  funext l
  change (externalTensorFamily π).character (N.leviEquiv l) = _
  rw [externalTensorFamily_character, externalTensorFamily_character]
  let f := fun j => (π j).character (N.leviEquiv l j)
  have hz (j) (hj : ¬ 0 < D.size j) : f j = 1 := by
    let := emptyBlock_subsingleton (F := F) j hj
    change (π j).character (N.leviEquiv l j) = 1
    rw [Subsingleton.elim (N.leviEquiv l j) 1, Representation.char_one,
      hzero j (Nat.eq_zero_of_not_pos hj)]
    simp
  calc
    ∏ j, f j = ∏ j ∈ Finset.univ.filter (fun j => 0 < D.size j), f j := by
      symm
      apply Finset.prod_filter_of_ne
      intro j _ hj
      by_contra h
      exact hj (hz j h)
    _ = ∏ j : {j // 0 < D.size j}, f j.val := Finset.prod_subtype _ (by simp) _
    _ = ∏ i, f (N.label i) :=
      (Equiv.prod_comp N.positiveLabels (fun j : {j // 0 < D.size j} => f j.val)).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      change (π (N.label i)).character (N.leviEquiv l (N.label i)) = _
      rw [N.leviEquiv_apply]
      rfl

/-- Irreducible degree-zero factors have character one and disappear from the tensor product. -/
def tensorEquiv (π : ∀ j, Representation k (GeneralLinear (D.size j) F) (W j))
    [∀ j, Representation.IsIrreducible (π j)] :
    Representation.Equiv ((externalTensorFamily π).comp N.leviEquiv.toMonoidHom)
      (externalTensorFamily (N.factors π)) :=
  N.tensorEquivOfZeroBlocks π (fun j hj => by
    let := emptyBlock_subsingleton (F := F) j (by omega)
    let : IsMulCommutative (GeneralLinear (D.size j) F) :=
      IsMulCommutative.of_comm (fun _ _ => Subsingleton.elim _ _)
    exact Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative (π j))

/-- Empty blocks may also be removed from a reducible inducing family, provided
their representation spaces are one-dimensional. -/
def productInductionEquivOfZeroBlocks
    (π : ∀ j, Representation k (GeneralLinear (D.size j) F) (W j))
    (hzero : ∀ j, D.size j = 0 → Module.finrank k (W j) = 1) :
    Representation.Equiv (D.induction (externalTensorFamily π))
      (parabolicProduct N.composition (N.factors π)) :=
  (N.inductionEquiv (externalTensorFamily π)).trans
    (coindEquiv (FiniteGeneralLinear.parabolic N.composition).subtype
      (representationCompEquiv (leviProjection N.composition)
        (N.tensorEquivOfZeroBlocks π hzero)))

/-- Remark 3.5: empty irreducible factors are omitted from parabolic induction. -/
def productInductionEquiv (π : ∀ j, Representation k (GeneralLinear (D.size j) F) (W j))
    [∀ j, Representation.IsIrreducible (π j)] :
    Representation.Equiv (D.induction (externalTensorFamily π))
      (parabolicProduct N.composition (N.factors π)) :=
  (N.inductionEquiv (externalTensorFamily π)).trans
    (coindEquiv (FiniteGeneralLinear.parabolic N.composition).subtype
      (representationCompEquiv (leviProjection N.composition) (N.tensorEquiv π)))

end FiniteGeneralLinear.BlockDecomposition.Normalization
