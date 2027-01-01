module

public import FiniteGeneralLinear.Core.MatrixGroups
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.GroupTheory.GroupExtension.Basic

/-!
# Levi decomposition and the mirabolic subgroup (§2.3)

The diagonal embedding splits the diagonal-block quotient. Every parabolic
element has a unique product decomposition into a diagonal element and an
element of the unipotent kernel.

## References

- Carmon2023, §2.3, Definition 2.16 (Levi, unipotent radical, and
parabolic factorization);
  Math738Lectures, Chapter 4, “Parabolic induction.”
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {F : Type*} [Field F] {n : ℕ}

/-- Embed the product of the block groups as diagonal matrices in `GL_n`. -/
def leviEmbedding (μ : Composition n) :
    (∀ i : Fin μ.length, GeneralLinear (μ.blocksFun i) F) →* GeneralLinear n F :=
  (Units.map
    (((Matrix.reindexRingEquiv F μ.blocksFinEquiv).toRingHom).comp
      (Matrix.blockDiagonal'RingHom (fun i => Fin (μ.blocksFun i)) F)).toMonoidHom).comp
    MulEquiv.piUnits.symm.toMonoidHom

theorem leviEmbedding_apply_cell (μ : Composition n)
    (d : ∀ i : Fin μ.length, GeneralLinear (μ.blocksFun i) F)
    (a b : Σ i : Fin μ.length, Fin (μ.blocksFun i)) :
    (leviEmbedding μ d).val (μ.blocksFinEquiv a) (μ.blocksFinEquiv b) =
      Matrix.blockDiagonal' (fun i => (d i).val) a b := by
  change Matrix.blockDiagonal' (fun i => (d i).val)
    (μ.blocksFinEquiv.symm (μ.blocksFinEquiv a))
    (μ.blocksFinEquiv.symm (μ.blocksFinEquiv b)) = _
  simp

theorem leviEmbedding_mem_levi (μ : Composition n)
    (d : ∀ i : Fin μ.length, GeneralLinear (μ.blocksFun i) F) :
    leviEmbedding μ d ∈ levi μ := by
  constructor
  · intro x y hxy
    obtain ⟨⟨i, a⟩, rfl⟩ := μ.blocksFinEquiv.surjective x
    obtain ⟨⟨j, b⟩, rfl⟩ := μ.blocksFinEquiv.surjective y
    change μ.index (μ.embedding j b) < μ.index (μ.embedding i a) at hxy
    simp only [μ.index_embedding] at hxy
    rw [leviEmbedding_apply_cell]
    exact Matrix.blockDiagonal'_apply_ne _ _ _ (ne_of_gt hxy)
  · intro x y hxy
    obtain ⟨⟨i, a⟩, rfl⟩ := μ.blocksFinEquiv.surjective x
    obtain ⟨⟨j, b⟩, rfl⟩ := μ.blocksFinEquiv.surjective y
    change μ.index (μ.embedding i a) < μ.index (μ.embedding j b) at hxy
    simp only [μ.index_embedding] at hxy
    rw [leviEmbedding_apply_cell]
    exact Matrix.blockDiagonal'_apply_ne _ _ _ (ne_of_lt hxy)

/-- The diagonal embedding, with codomain restricted to the parabolic subgroup. -/
def leviSection (μ : Composition n) :
    (∀ i : Fin μ.length, GeneralLinear (μ.blocksFun i) F) →* parabolic (F := F) μ :=
  (leviEmbedding μ).codRestrict (parabolic μ)
    (fun d => levi_le_parabolic μ (leviEmbedding_mem_levi μ d))

@[simp]
theorem leviProjection_section (μ : Composition n)
    (d : ∀ i : Fin μ.length, GeneralLinear (μ.blocksFun i) F) :
    leviProjection μ (leviSection μ d) = d := by
  funext i
  apply Units.ext
  ext a b
  change (leviEmbedding μ d).val (μ.blocksFinEquiv ⟨i, a⟩)
    (μ.blocksFinEquiv ⟨i, b⟩) = (d i).val a b
  rw [leviEmbedding_apply_cell]
  exact Matrix.blockDiagonal'_apply_eq _ _ _ _

theorem leviProjection_surjective (μ : Composition n) :
    Function.Surjective (leviProjection (F := F) μ) :=
  fun d => ⟨leviSection μ d, leviProjection_section μ d⟩

/-- Projecting to the Levi and re-embedding keeps exactly the diagonal-block entries. -/
theorem leviEmbedding_projection_apply (μ : Composition n) (g : parabolic (F := F) μ)
    (x y : Fin n) :
    (leviEmbedding μ (leviProjection μ g)).val x y =
      if μ.index x = μ.index y then g.val.val x y else 0 := by
  obtain ⟨⟨i, a⟩, rfl⟩ := μ.blocksFinEquiv.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := μ.blocksFinEquiv.surjective y
  rw [leviEmbedding_apply_cell]
  change Matrix.blockDiagonal' (fun l => (leviProjection μ g l).val) ⟨i, a⟩ ⟨j, b⟩ =
    if μ.index (μ.embedding i a) = μ.index (μ.embedding j b) then _ else _
  simp only [μ.index_embedding]
  by_cases hij : i = j
  · subst j
    rw [Matrix.blockDiagonal'_apply_eq, ite_eq_left rfl]
    rfl
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij, ite_eq_right hij]

/-- Taking diagonal blocks and re-embedding fixes every Levi element. -/
theorem leviEmbedding_projection (μ : Composition n) (g : levi (F := F) μ) :
    leviEmbedding μ (leviProjection μ ⟨g.val, g.property.1⟩) = g.val := by
  apply Units.ext
  ext x y
  obtain ⟨⟨i, a⟩, rfl⟩ := μ.blocksFinEquiv.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := μ.blocksFinEquiv.surjective y
  rw [leviEmbedding_apply_cell]
  by_cases hij : i = j
  · subst j
    rw [Matrix.blockDiagonal'_apply_eq]
    rfl
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij]
    symm
    exact (mem_levi μ g.val).mp g.property _ _ (by
      simpa only [Composition.blocksFinEquiv, Equiv.coe_fn_mk, μ.index_embedding] using hij)

/-- Definition 2.16: the product of the block groups is isomorphic to `D_μ`. -/
def leviEquiv (μ : Composition n) :
    (∀ i : Fin μ.length, GeneralLinear (μ.blocksFun i) F) ≃* levi (F := F) μ where
  toFun d := ⟨leviEmbedding μ d, leviEmbedding_mem_levi μ d⟩
  invFun g := leviProjection μ ⟨g.val, g.property.1⟩
  left_inv := leviProjection_section μ
  right_inv g := Subtype.ext (leviEmbedding_projection μ g)
  map_mul' d e := Subtype.ext (map_mul (leviEmbedding μ) d e)

/-- The short exact sequence defined by the diagonal-block quotient. -/
def parabolicExtension (μ : Composition n) :
    GroupExtension (leviProjection (F := F) μ).ker (parabolic (F := F) μ)
      (∀ i : Fin μ.length, GeneralLinear (μ.blocksFun i) F) where
  inl := (leviProjection μ).ker.subtype
  rightHom := leviProjection μ
  inl_injective := Subtype.val_injective
  range_inl_eq_ker_rightHom := Subgroup.range_subtype _
  rightHom_surjective := leviProjection_surjective μ

/-- The block-diagonal embedding splits the parabolic extension. -/
def parabolicSplitting (μ : Composition n) : (parabolicExtension (F := F) μ).Splitting where
  toMonoidHom := leviSection μ
  rightInverse_rightHom := leviProjection_section μ

/-- Definition 2.16 as an isomorphism of groups, with the unipotent group
represented by the kernel inside the parabolic. -/
noncomputable def parabolicSemidirect (μ : Composition n) :
    (leviProjection (F := F) μ).ker ⋊[(parabolicSplitting μ).conjAct]
      (∀ i : Fin μ.length, GeneralLinear (μ.blocksFun i) F) ≃* parabolic (F := F) μ :=
  (parabolicSplitting μ).semidirectProductMulEquiv

/-- The kernel inside `P_μ` is the concrete subgroup `U_μ` inside `GL_n`. -/
noncomputable def unipotentKernelEquiv (μ : Composition n) :
    (leviProjection (F := F) μ).ker ≃* unipotentRadical (F := F) μ :=
  Subgroup.equivMapOfInjective _ (parabolic μ).subtype Subtype.val_injective

/-- The unipotent factor of a parabolic element. -/
def unipotentPart (μ : Composition n) (p : parabolic (F := F) μ) :
    (leviProjection (F := F) μ).ker :=
  ⟨(leviSection μ (leviProjection μ p))⁻¹ * p, by
    change leviProjection μ _ = 1
    simp⟩

/-- The factorization `P_μ = D_μ U_μ` in Definition 2.16. -/
theorem parabolic_factorization (μ : Composition n) (p : parabolic (F := F) μ) :
    leviSection μ (leviProjection μ p) * (unipotentPart μ p).val = p := by
  simp [unipotentPart]

/-- Uniqueness of the diagonal and unipotent factors. -/
theorem parabolic_factorization_unique (μ : Composition n) (p : parabolic (F := F) μ)
    (d : ∀ i : Fin μ.length, GeneralLinear (μ.blocksFun i) F)
    (u : (leviProjection (F := F) μ).ker) (h : leviSection μ d * u.val = p) :
    d = leviProjection μ p ∧ u = unipotentPart μ p := by
  have hd : d = leviProjection μ p := by
    have := congrArg (leviProjection μ) h
    simpa [show leviProjection μ u.val = 1 from u.property] using this
  refine ⟨hd, ?_⟩
  apply Subtype.ext
  change u.val = (leviSection μ (leviProjection μ p))⁻¹ * p
  rw [← hd, ← h]
  simp

/-- The mirabolic subgroup `H_{n+1}` in Definition 2.16. -/
def mirabolic (n : ℕ) : Subgroup (GeneralLinear (n + 1) F) where
  carrier := {g | g.val (Fin.last n) = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (Fin.last n)}
  one_mem' := rfl
  mul_mem' := by
    intro g h hg hh
    change g.val (Fin.last n) = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (Fin.last n) at hg
    change h.val (Fin.last n) = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (Fin.last n) at hh
    funext j
    change (g.val * h.val) (Fin.last n) j = _
    simp only [Matrix.mul_apply, hg]
    change ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) * h.val) (Fin.last n) j = _
    rw [one_mul]
    exact congrFun hh j
  inv_mem' := by
    intro g hg
    change g.val (Fin.last n) = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (Fin.last n) at hg
    funext j
    have he := congrFun (congrFun g.val_inv (Fin.last n)) j
    simp only [Matrix.mul_apply, hg] at he
    change ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) * g.inv) (Fin.last n) j = _ at he
    change g.inv (Fin.last n) j = _
    simpa only [one_mul] using he

end FiniteGeneralLinear
