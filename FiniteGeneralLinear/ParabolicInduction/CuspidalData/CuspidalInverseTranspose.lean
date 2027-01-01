module

public import FiniteGeneralLinear.ParabolicInduction.Products.ParabolicCommutativity
public import FiniteGeneralLinear.Whittaker.Characters.Involution

/-!
# Cuspidality under inverse conjugate transpose

The inverse-transpose automorphism exchanges opposite block parabolics.
Their unipotent radicals therefore have the same fixed-vector test for
cuspidality. Applying a field involution entrywise preserves each standard
unipotent radical. Combining these facts proves cuspidality of the factors
transported through a perfect sesquilinear pairing.

The proof uses the existing reversed block decomposition and inverse-transpose
automorphism. It works in every coefficient characteristic, without identifying
the pullback with a representation-theoretic contragredient.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F : Type*} [Field F] {n : ℕ}

namespace BlockDecomposition

/-- Reversing blocks preserves the number of nonempty blocks. -/
theorem reverse_active_card (D : BlockDecomposition n) :
    D.reverse.active.card = D.active.card := by
  apply Finset.card_nbij' Fin.rev Fin.rev
  · intro i hi
    change i.rev ∈ D.active
    apply (D.mem_active i.rev).mpr
    exact (D.reverse.mem_active i).mp hi
  · intro i hi
    change i.rev ∈ D.reverse.active
    rw [D.reverse.mem_active]
    simpa only [reverse, Fin.rev_rev] using (D.mem_active i).mp hi
  · intro i _
    exact Fin.rev_rev i
  · intro i _
    exact Fin.rev_rev i

/-- Transposition carries trivial diagonal blocks to trivial diagonal blocks
in the reversed parabolic. -/
theorem reverse_projection_eq_one_iff (D : BlockDecomposition n)
    (g : D.parabolic (F := F)) :
    D.reverse.projection (D.reverseParabolicEquiv g) = 1 ↔ D.projection g = 1 := by
  constructor
  · intro h
    funext i
    obtain ⟨j, rfl⟩ := (Fin.revPerm (n := D.length)).surjective i
    apply generalLinearTranspose.injective
    rw [Pi.one_apply, Whittaker.transpose_one]
    exact (D.reverse_projection g j).symm.trans (congrFun h j)
  · intro h
    funext i
    rw [D.reverse_projection, congrFun h i.rev]
    exact Whittaker.transpose_one

end BlockDecomposition

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Pullback by inverse transpose preserves cuspidality over an arbitrary
coefficient field: fixed vectors are tested on the opposite block radical. -/
theorem IsCuspidal.inverseTranspose (ρ : Representation k (GeneralLinear n F) V)
    (hρ : IsCuspidal ρ) :
    IsCuspidal (ρ.comp Whittaker.inverseTranspose.toMonoidHom) := by
  rw [isCuspidal_iff_no_fixed_vectors]
  intro μ hμ v hv
  let D := BlockDecomposition.ofComposition μ
  have hD : 1 < D.reverse.active.card := by
    rw [D.reverse_active_card]
    have ha : D.active = Finset.univ := by
      ext i
      simp only [BlockDecomposition.mem_active, Finset.mem_univ, iff_true]
      exact μ.one_le_blocksFun i
    simpa only [ha, Finset.card_univ, Fintype.card_fin] using hμ
  have hfix : v ∈ Representation.invariants
      ((ρ.comp D.reverse.parabolic.subtype).comp D.reverse.projection.ker.subtype) := by
    intro u
    let p := D.reverseParabolicEquiv.symm u.val
    have hp : D.projection p = 1 :=
      (D.reverse_projection_eq_one_iff p).mp (by
        simpa only [p, Equiv.apply_symm_apply] using
          (show D.reverse.projection u.val = 1 from u.property))
    let q : unipotentRadical (F := F) μ :=
      ⟨p.val⁻¹, (mem_unipotentRadical μ _).mpr
        ⟨(p⁻¹).property, by change D.projection p⁻¹ = 1; rw [map_inv, hp, inv_one]⟩⟩
    have he : Whittaker.inverseTranspose q.val = u.val.val := by
      change generalLinearTranspose (p.val⁻¹)⁻¹ = u.val.val
      rw [inv_inv]
      exact congrArg Subtype.val (D.reverseParabolicEquiv.apply_symm_apply u.val)
    have h := hv q
    change ρ (Whittaker.inverseTranspose q.val) v = v at h
    change ρ u.val.val v = v
    rwa [he] at h
  rwa [D.reverse.invariants_eq_bot_of_isCuspidal ρ hρ hD, Submodule.mem_bot] at hfix

variable (σ : F →+* F) (hσ : Function.Involutive σ)

/-- A field involution acts entrywise on invertible matrices. -/
def generalLinearCoefficientInvolution : GeneralLinear n F ≃* GeneralLinear n F where
  toFun := Matrix.GeneralLinearGroup.map σ
  invFun := Matrix.GeneralLinearGroup.map σ
  left_inv g := by apply Units.ext; ext i j; exact hσ (g.val i j)
  right_inv g := by apply Units.ext; ext i j; exact hσ (g.val i j)
  map_mul' := (Matrix.GeneralLinearGroup.map σ).map_mul

/-- Applying the entrywise involution twice restores the matrix. -/
@[simp]
theorem generalLinearCoefficientInvolution_twice (g : GeneralLinear n F) :
    generalLinearCoefficientInvolution σ hσ
      (generalLinearCoefficientInvolution σ hσ g) = g :=
  (generalLinearCoefficientInvolution σ hσ).left_inv g

/-- Entrywise field maps preserve the standard unipotent radical. -/
theorem generalLinear_map_mem_unipotentRadical (μ : Composition n)
    (g : GeneralLinear n F) (hg : g ∈ unipotentRadical μ) :
    Matrix.GeneralLinearGroup.map σ g ∈ unipotentRadical μ := by
  obtain ⟨hg, hp⟩ := (mem_unipotentRadical μ g).mp hg
  have hpar : Matrix.GeneralLinearGroup.map σ g ∈ parabolic μ := by
    intro i j hij
    change σ (g.val i j) = 0
    rw [hg hij, map_zero]
  apply (mem_unipotentRadical μ _).mpr
  refine ⟨hpar, ?_⟩
  funext i
  apply Units.ext
  ext a b
  have he := congrArg (fun d : LeviGroup (F := F) μ => (d i).val a b) hp
  change σ (g.val (μ.embedding i a) (μ.embedding i b)) =
    (1 : Matrix (Fin (μ.blocksFun i)) _ F) a b
  change g.val (μ.embedding i a) (μ.embedding i b) =
    (1 : Matrix (Fin (μ.blocksFun i)) _ F) a b at he
  rw [he]
  by_cases hab : a = b <;> simp only [Matrix.one_apply, hab, ite_true, ite_false,
    map_one, map_zero]

/-- Pullback by an entrywise field involution preserves cuspidality in
every coefficient characteristic. -/
theorem IsCuspidal.coefficientInvolution (ρ : Representation k (GeneralLinear n F) V)
    (hρ : IsCuspidal ρ) :
    IsCuspidal (ρ.comp (generalLinearCoefficientInvolution σ hσ).toMonoidHom) := by
  rw [isCuspidal_iff_no_fixed_vectors] at hρ ⊢
  intro μ hμ v hv
  apply hρ μ hμ v
  intro u
  let q : unipotentRadical (F := F) μ :=
    ⟨Matrix.GeneralLinearGroup.map σ u.val,
      generalLinear_map_mem_unipotentRadical σ μ u.val u.property⟩
  have h := hv q
  change ρ (generalLinearCoefficientInvolution σ hσ
    (generalLinearCoefficientInvolution σ hσ u.val)) v = v at h
  simpa only [generalLinearCoefficientInvolution_twice] using h

/-- The group automorphism occurring on the other side of a perfect
sesquilinear pairing. -/
def conjugateInverseTranspose : GeneralLinear n F ≃* GeneralLinear n F :=
  Whittaker.inverseTranspose.trans (generalLinearCoefficientInvolution σ hσ)

/-- Matrix entries of inverse conjugate transpose. -/
theorem conjugateInverseTranspose_entry (g : GeneralLinear n F) (i j : Fin n) :
    (conjugateInverseTranspose σ hσ g).val i j = σ ((g⁻¹).val j i) := rfl

/-- Inverse conjugate transpose is involutive. -/
@[simp]
theorem conjugateInverseTranspose_twice (g : GeneralLinear n F) :
    conjugateInverseTranspose σ hσ (conjugateInverseTranspose σ hσ g) = g := by
  apply Units.ext
  ext i j
  exact hσ (g.val i j)

/-- The determinant of the paired action is the inverse conjugate of the
original determinant. -/
theorem conjugateInverseTranspose_det (g : GeneralLinear n F) :
    Matrix.GeneralLinearGroup.det (conjugateInverseTranspose σ hσ g) =
      (Units.map σ.toMonoidHom (Matrix.GeneralLinearGroup.det g))⁻¹ := by
  have ht : Matrix.GeneralLinearGroup.det (Whittaker.inverseTranspose g) =
      (Matrix.GeneralLinearGroup.det g)⁻¹ := by
    rw [← map_inv]
    apply Units.ext
    exact Matrix.det_transpose (g⁻¹).val
  change Matrix.GeneralLinearGroup.det
    (Matrix.GeneralLinearGroup.map σ (Whittaker.inverseTranspose g)) = _
  rw [Matrix.GeneralLinearGroup.map_det, ht, map_inv]
  rfl

/-- The paired factor of a cuspidal representation is cuspidal. This is
the support transport used for nondegenerate zeta multiplicity one. -/
theorem IsCuspidal.conjugateInverseTranspose
    (ρ : Representation k (GeneralLinear n F) V) (hρ : IsCuspidal ρ) :
    IsCuspidal (ρ.comp (conjugateInverseTranspose σ hσ).toMonoidHom) :=
  (hρ.coefficientInvolution σ hσ ρ).inverseTranspose _

end FiniteGeneralLinear
