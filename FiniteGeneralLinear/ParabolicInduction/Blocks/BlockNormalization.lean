module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.BlockDecomposition
public import FiniteGeneralLinear.ParabolicInduction.Blocks.BlockPermutations
public import FiniteGeneralLinear.ParabolicInduction.Products.ParabolicAdjunction

/-!
# Removing empty blocks

An ordered block decomposition is conjugate to the standard parabolic obtained
by deleting its empty blocks. In particular, cuspidality applies to all ordered
coordinate decompositions, including the rows and columns of a parameter matrix.

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.BlockDecomposition

variable {n : ℕ}

/-- The block sizes add up to the ambient dimension. -/
theorem sum_size (D : BlockDecomposition n) : ∑ i, D.size i = n := by
  simpa using Fintype.card_congr D.coordinates

/-- The labels of the nonempty blocks, in their original order. -/
def active (D : BlockDecomposition n) : Finset (Fin D.length) :=
  Finset.univ.filter (fun i => 0 < D.size i)

@[simp]
theorem mem_active (D : BlockDecomposition n) (i : Fin D.length) :
    i ∈ D.active ↔ 0 < D.size i := by simp [active]

/-- Data identifying the positive blocks with a composition. -/
structure Normalization (D : BlockDecomposition n) where
  /-- The positive composition obtained by discarding zero-sized blocks. -/
  composition : Composition n
  /-- The order-preserving inclusion of the surviving blocks in the original block family. -/
  label : Fin composition.length ↪o Fin D.length
  size_eq : ∀ i, composition.blocksFun i = D.size (label i)
  covers : ∀ j, 0 < D.size j → ∃ i, label i = j

/-- Empty blocks can be deleted without changing the order of the others. -/
theorem nonempty_normalization (D : BlockDecomposition n) : Nonempty D.Normalization := by
  classical
  let e := D.active.orderIsoOfFin rfl
  let f : Fin D.active.card → ℕ := fun i => D.size (e i).val
  have hpos (i) : 0 < f i := (D.mem_active _).mp (e i).property
  have hsum : ∑ i, f i = n := by
    calc
      ∑ i, f i = ∑ j : D.active, D.size j.val :=
        Equiv.sum_comp e.toEquiv (fun j : D.active => D.size j.val)
      _ = ∑ j ∈ D.active, D.size j := Finset.sum_coe_sort _ _
      _ = ∑ j, D.size j := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        have := mt (D.mem_active j).mpr hj
        omega
      _ = n := D.sum_size
  let μ : Composition n :=
    { blocks := List.ofFn f
      blocks_pos := by
        intro a ha
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
        exact hpos i
      blocks_sum := by rw [List.sum_ofFn]; exact hsum }
  have hlen : μ.length = D.active.card := List.length_ofFn
  let label : Fin μ.length ↪o Fin D.length :=
    (Fin.castOrderIso hlen).toOrderEmbedding.trans
      (e.toOrderEmbedding.trans (OrderEmbedding.subtype _))
  refine ⟨⟨μ, label, ?_, ?_⟩⟩
  · intro i
    change (List.ofFn f).get i = D.size (label i)
    rw [List.get_ofFn]
    rfl
  · intro j hj
    let a : D.active := ⟨j, (D.mem_active j).mpr hj⟩
    refine ⟨(Fin.castOrderIso hlen).symm (e.symm a), ?_⟩
    change (e ((Fin.castOrderIso hlen) ((Fin.castOrderIso hlen).symm (e.symm a)))).val = j
    simp [a]

/-- A chosen positive normalization. -/
def normalization (D : BlockDecomposition n) : D.Normalization :=
  Classical.choice D.nonempty_normalization

namespace Normalization

variable {D : BlockDecomposition n} (N : D.Normalization)

/-- Coordinate map before flattening the positive composition. -/
def cellMap (a : Σ i, Fin (N.composition.blocksFun i)) : Σ j, Fin (D.size j) :=
  ⟨N.label a.1, Fin.cast (N.size_eq a.1) a.2⟩

theorem cellMap_bijective : Function.Bijective N.cellMap := by
  constructor
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    have hij : i = j := N.label.injective (congrArg Sigma.fst h)
    subst j
    have hab : a = b := Fin.ext (congrArg (fun x => x.2.val) h)
    subst b
    rfl
  · rintro ⟨j, a⟩
    obtain ⟨i, rfl⟩ := N.covers j (Nat.zero_lt_of_lt a.isLt)
    exact ⟨⟨i, Fin.cast (N.size_eq i).symm a⟩, by simp [cellMap]⟩

/-- Deleting empty fibers does not change the set of coordinates. -/
def cells : (Σ i, Fin (N.composition.blocksFun i)) ≃ Σ j, Fin (D.size j) :=
  Equiv.ofBijective N.cellMap N.cellMap_bijective

/-- The permutation placing the positive composition in the specified coordinates. -/
def permutation : Equiv.Perm (Fin n) :=
  N.composition.blocksFinEquiv.symm.trans (N.cells.trans D.coordinates)

@[simp]
theorem permutation_embedding (i) (a : Fin (N.composition.blocksFun i)) :
    N.permutation (N.composition.embedding i a) =
      D.coordinates ⟨N.label i, Fin.cast (N.size_eq i) a⟩ := by
  change D.coordinates (N.cells (N.composition.blocksFinEquiv.symm
    (N.composition.blocksFinEquiv ⟨i, a⟩))) = _
  rw [Equiv.symm_apply_apply]
  rfl

@[simp]
theorem index_permutation (x : Fin n) :
    D.index (N.permutation x) = N.label (N.composition.index x) := by
  obtain ⟨⟨i, a⟩, rfl⟩ := N.composition.blocksFinEquiv.surjective x
  change D.index (N.permutation (N.composition.embedding i a)) = _
  rw [N.permutation_embedding, D.index_coordinates]
  simp [Composition.blocksFinEquiv, Composition.index_embedding]

/-- The number of positive blocks is the length of the normalization. -/
theorem length_eq : N.composition.length = D.active.card := by
  classical
  let e : Fin N.composition.length ≃ D.active :=
    Equiv.ofBijective
      (fun i => ⟨N.label i, (D.mem_active _).mpr (by
        rw [← N.size_eq]
        exact N.composition.one_le_blocksFun i)⟩)
      ⟨fun i j h => N.label.injective (congrArg Subtype.val h), by
        rintro ⟨j, hj⟩
        obtain ⟨i, rfl⟩ := N.covers j ((D.mem_active j).mp hj)
        exact ⟨i, rfl⟩⟩
  simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr e

variable {F : Type*} [Field F]

/-- The change of coordinates, as an inner automorphism of the matrix group. -/
def conjugation : GeneralLinear n F ≃* GeneralLinear n F :=
  MulAut.conj (permutationMatrix N.permutation)

@[simp]
theorem conjugation_entry (g : GeneralLinear n F) (x y : Fin n) :
    (N.conjugation g).val (N.permutation x) (N.permutation y) = g.val x y := by
  change ((permutationMatrix N.permutation).val * g.val *
    ((permutationMatrix N.permutation)⁻¹).val : Matrix (Fin n) (Fin n) F) _ _ = _
  rw [← map_inv permutationMatrix, permutationMatrix_conjugate]
  simp

/-- The normalized standard parabolic and the original parabolic are conjugate. -/
theorem conjugation_mem_parabolic_iff (g : GeneralLinear n F) :
    N.conjugation g ∈ D.parabolic ↔ g ∈ FiniteGeneralLinear.parabolic N.composition := by
  constructor
  · intro hg x y hxy
    have h := hg (show D.index (N.permutation y) < D.index (N.permutation x) by
      simpa only [N.index_permutation, N.label.lt_iff_lt] using hxy)
    simpa only [N.conjugation_entry] using h
  · intro hg x y hxy
    obtain ⟨x, rfl⟩ := N.permutation.surjective x
    obtain ⟨y, rfl⟩ := N.permutation.surjective y
    rw [N.conjugation_entry]
    apply hg
    simpa only [N.index_permutation, N.label.lt_iff_lt] using hxy

/-- Restriction of the change of coordinates to the parabolics. -/
def parabolicEquiv : FiniteGeneralLinear.parabolic (F := F) N.composition ≃* D.parabolic (F := F)
  where
  toFun g := ⟨N.conjugation g.val, (N.conjugation_mem_parabolic_iff g.val).mpr g.property⟩
  invFun g := ⟨N.conjugation.symm g.val, (N.conjugation_mem_parabolic_iff _).mp
    (by simp)⟩
  left_inv g := Subtype.ext (N.conjugation.symm_apply_apply g.val)
  right_inv g := Subtype.ext (N.conjugation.apply_symm_apply g.val)
  map_mul' g h := Subtype.ext (N.conjugation.map_mul g.val h.val)

/-- Conjugation and deletion of empty blocks preserve the unipotent kernel. -/
theorem projection_eq_one_iff (g : FiniteGeneralLinear.parabolic (F := F) N.composition) :
    D.projection (N.parabolicEquiv g) = 1 ↔ leviProjection N.composition g = 1 := by
  constructor
  · intro hg
    funext i
    apply Units.ext
    ext a b
    have h := congrArg (fun d : D.Levi (F := F) =>
      (d (N.label i)).val (Fin.cast (N.size_eq i) a) (Fin.cast (N.size_eq i) b)) hg
    change (N.conjugation g.val).val
      (D.coordinates ⟨N.label i, Fin.cast (N.size_eq i) a⟩)
      (D.coordinates ⟨N.label i, Fin.cast (N.size_eq i) b⟩) = _ at h
    rw [← N.permutation_embedding, ← N.permutation_embedding, N.conjugation_entry] at h
    change g.val.val (N.composition.embedding i a) (N.composition.embedding i b) =
      (1 : Matrix (Fin (D.size (N.label i))) _ F) (Fin.cast (N.size_eq i) a)
        (Fin.cast (N.size_eq i) b) at h
    change g.val.val (N.composition.embedding i a) (N.composition.embedding i b) =
      (1 : Matrix (Fin (N.composition.blocksFun i)) _ F) a b
    simpa only [Matrix.one_apply, Fin.cast_inj] using h
  · intro hg
    funext j
    apply Units.ext
    ext a b
    obtain ⟨i, rfl⟩ := N.covers j (Nat.zero_lt_of_lt a.isLt)
    let a' := Fin.cast (N.size_eq i).symm a
    let b' := Fin.cast (N.size_eq i).symm b
    have ha : Fin.cast (N.size_eq i) a' = a := by simp [a']
    have hb : Fin.cast (N.size_eq i) b' = b := by simp [b']
    have h := congrArg (fun d : LeviGroup (F := F) N.composition => (d i).val a' b') hg
    change (N.conjugation g.val).val (D.coordinates ⟨N.label i, a⟩)
      (D.coordinates ⟨N.label i, b⟩) = (1 : Matrix _ _ F) a b
    rw [← ha, ← hb, ← N.permutation_embedding, ← N.permutation_embedding,
      N.conjugation_entry]
    change g.val.val (N.composition.embedding i a') (N.composition.embedding i b') =
      (1 : Matrix (Fin (N.composition.blocksFun i)) _ F) a' b' at h
    simpa only [Matrix.one_apply, Fin.cast_inj] using h

end Normalization

variable {F k V : Type*} [Field F] [Field k] [AddCommGroup V] [Module k V]

/-- Cuspidality forces vanishing for every coordinate decomposition with at least
 two nonempty blocks, including decompositions with empty blocks.
-/
theorem invariants_eq_bot_of_isCuspidal (D : BlockDecomposition n)
    (ρ : Representation k (GeneralLinear n F) V) (hρ : IsCuspidal ρ)
    (hD : 1 < D.active.card) :
    Representation.invariants ((ρ.comp D.parabolic.subtype).comp D.projection.ker.subtype) = ⊥ := by
  let N := D.normalization
  have hμ : 1 < N.composition.length := by rw [N.length_eq]; exact hD
  rw [Submodule.eq_bot_iff]
  intro v hv
  let w := permutationMatrix (F := F) N.permutation
  have hfix : ρ w⁻¹ v ∈ FiniteGeneralLinear.jacquet ρ (unipotentRadical N.composition) 1 := by
    rw [mem_jacquet]
    intro u
    obtain ⟨p, hp, hpu⟩ := u.property
    have hp' : D.projection (N.parabolicEquiv p) = 1 := (N.projection_eq_one_iff p).mpr hp
    have hv' := hv ⟨N.parabolicEquiv p, hp'⟩
    change ρ (w * p.val * w⁻¹) v = v at hv'
    change ρ u.val (ρ w⁻¹ v) = (1 : kˣ).val • ρ w⁻¹ v
    rw [Units.val_one, one_smul, ← hpu]
    calc
      ρ p.val (ρ w⁻¹ v) = ρ w⁻¹ (ρ (w * p.val * w⁻¹) v) := by
        simp only [map_mul, Module.End.mul_apply]
        simp
      _ = ρ w⁻¹ v := congrArg (ρ w⁻¹) hv'
  have hz : ρ w⁻¹ v = 0 := by
    have := hρ N.composition hμ
    rwa [this, Submodule.mem_bot] at hfix
  have := congrArg (ρ w) hz
  simpa using this

end FiniteGeneralLinear.BlockDecomposition
