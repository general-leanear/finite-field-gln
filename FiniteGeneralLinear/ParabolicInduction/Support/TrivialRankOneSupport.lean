module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.TwoBlocks
public import FiniteGeneralLinear.ParabolicInduction.Support.CuspidalSupportSingleton
public import FiniteGeneralLinear.ParabolicInduction.Support.BlockSupportProduct
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.ProductFixedVectors

/-!
# Detecting the trivial rank-one cuspidal factor

A vector in a maximal Jacquet module fixed by its `GL₁` factor forces the
trivial rank-one character into cuspidal support.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open BlockDecomposition

variable {F k V : Type*} [Field F] [Finite F] [Field k] [CharZero k] [IsAlgClosed k]
  [AddCommGroup V] [Module k V] [Module.Finite k V] {n a : ℕ}

-- The adjunction transports maps between several nested invariant subspaces.
/-- The rank-one fixed-vector criterion for cuspidal support.

Reference: Carmon2023, Theorem 3.18, Proposition 3.22, Definition
3.23 and Corollaries 3.25–3.27
(cuspidal supports and homogeneous factorization); Math738Lectures, Chapter 4, section on cuspidal
representations.
-/
theorem trivialRankOne_mem_support_of_jacquet_fixed
    (e : Fin a ⊕ Fin 1 ≃ Fin n) (π : Representation k (GeneralLinear n F) V)
    [Representation.IsIrreducible π]
    (v : Representation.invariants ((π.comp (two e).parabolic.subtype).comp
      (two e).projection.ker.subtype)) (hv : v ≠ 0)
    (hfix : ∀ h : GeneralLinear 1 F,
      (two e).jacquet π ((twoLeviEquiv e).symm (1, h)) v = v) :
    trivialRankOneClass (F := F) (k := k) ∈ cuspidalSupport π := by
  let D := two e
  let J : Representation k (D.Levi (F := F)) _ := D.jacquet π
  let E := twoLeviEquiv (F := F) e
  let J' := J.comp E.symm.toMonoidHom
  obtain ⟨S, hS, A, hA⟩ := exists_first_factor_quotient J' v hv hfix
  let := hS
  let χ₀ : IrreducibleCharacter k (GeneralLinear a F) :=
    IrreducibleCharacter.ofRepresentation (V := S.toSubmodule) S.toRepresentation
  let χ : ∀ i : Fin 2, IrreducibleCharacter k (GeneralLinear (twoSizes a 1 i) F) :=
    Fin.cases χ₀ (fun _ => trivialIrreducibleCharacter)
  let τ := externalTensorFamily (fun i => (χ i).representation)
  let p : D.Levi (F := F) →* GeneralLinear a F := (MonoidHom.fst _ _).comp E.toMonoidHom
  have hc : Representation.character (V := S.toSubmodule) (S.toRepresentation.comp p) =
      τ.character := by
    funext g
    have ht := externalTensorFamily_character (fun i => (χ i).representation) g
    change τ.character g = _ at ht
    conv_rhs => rw [ht, Fin.prod_univ_two]
    simp only [IrreducibleCharacter.representation_character]
    change Representation.character (V := S.toSubmodule) S.toRepresentation (g 0) =
      Representation.character (V := S.toSubmodule) S.toRepresentation (g 0) *
      (trivialIrreducibleCharacter (k := k) (G := GeneralLinear 1 F)).val (g 1)
    exact ((congrArg (fun z : k =>
      Representation.character (V := S.toSubmodule) S.toRepresentation (g 0) * z)
      (trivialIrreducibleCharacter_val (g 1))).trans (mul_one _)).symm
  obtain ⟨L⟩ := (representation_equiv_iff_character_eq (V := S.toSubmodule)
    (W := PiTensorProduct k (fun i => Fin (χ i).dimension → k))
    (S.toRepresentation.comp p) τ).mpr hc
  let A' : Representation.IntertwiningMap J (S.toRepresentation.comp p) :=
    ⟨A.toLinearMap, fun g => by
      have he := A.isIntertwining' (E g)
      change A.toLinearMap.comp (J (E.symm (E g))) =
        (S.toRepresentation (E g).1).comp A.toLinearMap at he
      exact (congrArg (fun t => A.toLinearMap.comp (J t))
        (E.symm_apply_apply g)).symm.trans he⟩
  have hA' : A' ≠ 0 := by
    intro h
    apply hA
    apply Representation.IntertwiningMap.ext
    have he := congrArg (fun C : Representation.IntertwiningMap J (S.toRepresentation.comp p) =>
      C.toLinearMap) h
    exact he
  let B := L.toIntertwiningMap.comp A'
  have hB : B ≠ 0 := by
    intro h
    apply hA'
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro w
    change A' w = 0
    apply L.toLinearEquiv.injective
    exact (congrArg (fun C : J.IntertwiningMap τ => C w) h).trans
      L.toLinearEquiv.map_zero.symm
  have hdim : Module.finrank k (π.IntertwiningMap (D.induction τ)) ≠ 0 := by
    rw [(D.adjunction π τ).finrank_eq]
    exact Nat.ne_of_gt ((Module.finrank_pos_iff_exists_ne_zero (R := k)).mpr ⟨B, hB⟩)
  have hs := D.cuspidalSupport_of_induction_multiplicity_ne_zero
    (fun i => (χ i).representation) π hdim
  rw [hs, Fin.sum_univ_two]
  apply Multiset.mem_add.mpr
  right
  change trivialRankOneClass ∈ cuspidalSupport
    (trivialIrreducibleCharacter (k := k) (G := GeneralLinear 1 F)).representation
  rw [cuspidalSupport_of_isCuspidal _ (by decide) (isCuspidal_degree_one _)]
  apply Multiset.mem_singleton.mpr
  change (⟨1, trivialIrreducibleCharacter (k := k) (G := GeneralLinear 1 F)⟩ :
      GeneralLinearIrreducible F k) = ⟨1, IrreducibleCharacter.ofRepresentation
        (trivialIrreducibleCharacter (k := k) (G := GeneralLinear 1 F)).representation⟩
  apply congrArg (fun χ : IrreducibleCharacter k (GeneralLinear 1 F) =>
    (⟨1, χ⟩ : GeneralLinearIrreducible F k))
  apply Subtype.ext
  exact (IrreducibleCharacter.representation_character _).symm

end FiniteGeneralLinear
