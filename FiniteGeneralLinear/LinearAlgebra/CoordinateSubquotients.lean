module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Bases on coordinate subspaces and quotients

When a subspace is specified by the vanishing of selected coordinates,
restriction gives its coordinates and the complementary coordinates give
the quotient. The resulting bases retain their original indices. This
allows common and paired intersection factors to retain the original
cuspidal row labels.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {E X ι : Type*} [Field E] [AddCommGroup X] [Module E X] [Fintype ι]
  (b : Module.Basis ι E X) (s : Set ι) (P : Submodule E X)
  (hP : ∀ x, x ∈ P ↔ ∀ i ∉ s, b.equivFun x i = 0)

/-- Restrict the original coordinates to the indices spanning the
specified subspace. -/
def coordinateSubmoduleEquiv : P ≃ₗ[E] (s → E) := by
  classical
  let f : P →ₗ[E] (s → E) :=
    { toFun x i := b.equivFun x.val i.val
      map_add' _ _ := by ext i; simp only [Submodule.coe_add, map_add, Pi.add_apply]
      map_smul' _ _ := by
        ext i
        simp only [SetLike.val_smul, map_smul, Pi.smul_apply, RingHom.id_apply] }
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y h
    apply Subtype.ext
    apply b.equivFun.injective
    funext i
    by_cases hi : i ∈ s
    · exact congrFun h ⟨i, hi⟩
    · rw [(hP x.val).mp x.property i hi, (hP y.val).mp y.property i hi]
  · intro y
    let v : ι → E := fun i => if hi : i ∈ s then y ⟨i, hi⟩ else 0
    have hv : b.equivFun.symm v ∈ P := by
      rw [hP]
      intro i hi
      simp only [LinearEquiv.apply_symm_apply, v, dite_eq_right hi]
    refine ⟨⟨b.equivFun.symm v, hv⟩, ?_⟩
    ext i
    change b.equivFun (b.equivFun.symm v) i.val = y i
    simp only [LinearEquiv.apply_symm_apply, v, dite_eq_left i.property]

/-- The subspace coordinates are the corresponding original coordinates. -/
theorem coordinateSubmoduleEquiv_apply (x : P) (i : s) :
    coordinateSubmoduleEquiv b s P hP x i = b.equivFun x.val i.val := rfl

/-- The basis on a coordinate subspace, with its original indices. -/
def coordinateSubmoduleBasis : Module.Basis s E P := by
  classical
  exact Module.Basis.ofEquivFun (coordinateSubmoduleEquiv b s P hP)

/-- Coordinate evaluation in the subspace basis. -/
theorem coordinateSubmoduleBasis_equivFun (x : P) (i : s) :
    (coordinateSubmoduleBasis b s P hP).equivFun x i = b.equivFun x.val i.val := by
  rw [coordinateSubmoduleBasis, Module.Basis.equivFun_ofEquivFun]
  rfl

/-- A coordinate-subspace basis vector is the same original basis vector. -/
theorem coordinateSubmoduleBasis_coe (i : s) :
    ((coordinateSubmoduleBasis b s P hP) i).val = b i.val := by
  classical
  apply b.equivFun.injective
  funext j
  by_cases hj : j ∈ s
  · rw [← coordinateSubmoduleBasis_equivFun b s P hP _ ⟨j, hj⟩]
    simp only [Module.Basis.equivFun_self, Subtype.ext_iff]
  · rw [(hP _).mp ((coordinateSubmoduleBasis b s P hP) i).property j hj]
    have hne : i.val ≠ j := fun h => hj (h ▸ i.property)
    simp only [Module.Basis.equivFun_self, ite_eq_right hne]

/-- Forget the coordinates supported in the subspace. -/
def coordinateQuotientProjection : X →ₗ[E] ((sᶜ : Set ι) → E) where
  toFun x i := b.equivFun x i.val
  map_add' _ _ := by ext i; simp only [map_add, Pi.add_apply]
  map_smul' _ _ := by ext i; simp only [map_smul, Pi.smul_apply, RingHom.id_apply]

include hP in
/-- The kernel of the complementary-coordinate projection is exactly
the specified coordinate subspace. -/
theorem coordinateQuotientProjection_ker :
    (coordinateQuotientProjection b s).ker = P := by
  ext x
  rw [hP]
  constructor
  · intro hx i hi
    exact congrFun (LinearMap.mem_ker.mp hx) ⟨i, hi⟩
  · intro hx
    apply LinearMap.mem_ker.mpr
    funext i
    exact hx i.val i.property

/-- Complementary coordinates can be prescribed independently. -/
theorem coordinateQuotientProjection_surjective :
    Function.Surjective (coordinateQuotientProjection b s) := by
  classical
  intro y
  let v : ι → E := fun i => if hi : i ∈ sᶜ then y ⟨i, hi⟩ else 0
  refine ⟨b.equivFun.symm v, ?_⟩
  ext i
  change b.equivFun (b.equivFun.symm v) i.val = y i
  simp only [LinearEquiv.apply_symm_apply, v, dite_eq_left i.property]

/-- The quotient is linearly identified with the complementary
coordinates, by the actual quotient map. -/
def coordinateQuotientEquiv : (X ⧸ P) ≃ₗ[E] ((sᶜ : Set ι) → E) := by
  let f := coordinateQuotientProjection b s
  have hker : f.ker = P := coordinateQuotientProjection_ker b s P hP
  let q := P.liftQ f hker.symm.le
  apply LinearEquiv.ofBijective q
  constructor
  · exact LinearMap.ker_eq_bot.mp (P.ker_liftQ_eq_bot f hker.symm.le hker.le)
  · intro y
    obtain ⟨x, hx⟩ := coordinateQuotientProjection_surjective b s y
    exact ⟨Submodule.Quotient.mk x, hx⟩

/-- The quotient equivalence reads complementary coordinates of any
representative. -/
theorem coordinateQuotientEquiv_mk (x : X) (i : (sᶜ : Set ι)) :
    coordinateQuotientEquiv b s P hP (Submodule.Quotient.mk x) i = b.equivFun x i.val := rfl

/-- The quotient basis indexed by the complementary original indices. -/
def coordinateQuotientBasis : Module.Basis (sᶜ : Set ι) E (X ⧸ P) := by
  classical
  exact Module.Basis.ofEquivFun (coordinateQuotientEquiv b s P hP)

/-- Coordinate evaluation in the quotient basis uses the same original
coordinates on every representative. -/
theorem coordinateQuotientBasis_equivFun_mk (x : X) (i : (sᶜ : Set ι)) :
    (coordinateQuotientBasis b s P hP).equivFun (Submodule.Quotient.mk x) i =
      b.equivFun x i.val := by
  rw [coordinateQuotientBasis, Module.Basis.equivFun_ofEquivFun]
  rfl

/-- A complementary-coordinate basis vector is the class of the same
original basis vector in the quotient. -/
theorem coordinateQuotientBasis_eq_mk (i : (sᶜ : Set ι)) :
    coordinateQuotientBasis b s P hP i = Submodule.Quotient.mk (b i.val) := by
  classical
  apply (coordinateQuotientBasis b s P hP).equivFun.injective
  funext j
  rw [coordinateQuotientBasis_equivFun_mk]
  simp only [Module.Basis.equivFun_self, Subtype.ext_iff]

include hP in
/-- Taking the image of a second coordinate subspace in the quotient
keeps exactly its complementary coordinates. This also covers flags
whose stages intersect the quotient kernel nontrivially. -/
theorem coordinateQuotientBasis_mem_map (t : Set ι) (T : Submodule E X)
    (hT : ∀ x, x ∈ T ↔ ∀ i ∉ t, b.equivFun x i = 0) (y : X ⧸ P) :
    y ∈ T.map P.mkQ ↔
      ∀ i : (sᶜ : Set ι), i.val ∉ t →
        (coordinateQuotientBasis b s P hP).equivFun y i = 0 := by
  classical
  constructor
  · rintro ⟨x, hx, rfl⟩ i hi
    exact (coordinateQuotientBasis_equivFun_mk b s P hP x i).trans
      ((hT x).mp hx i.val hi)
  · intro hy
    induction y using Submodule.Quotient.induction_on with
    | _ x =>
      let v : ι → E := fun i => if i ∈ sᶜ then b.equivFun x i else 0
      let z := b.equivFun.symm v
      have hz : z ∈ T := by
        rw [hT]
        intro i hi
        change b.equivFun (b.equivFun.symm v) i = 0
        rw [LinearEquiv.apply_symm_apply]
        dsimp only [v]
        split_ifs with hs
        · exact (coordinateQuotientBasis_equivFun_mk b s P hP x ⟨i, hs⟩).symm.trans
            (hy ⟨i, hs⟩ hi)
        · rfl
      refine ⟨z, hz, ?_⟩
      apply (Submodule.Quotient.eq P).mpr
      rw [hP]
      intro i hi
      change b.equivFun (b.equivFun.symm v - x) i = 0
      simp only [map_sub, LinearEquiv.apply_symm_apply, Pi.sub_apply, v,
        Set.mem_compl_iff, ite_eq_left hi, sub_self]

end FiniteGeneralLinear
