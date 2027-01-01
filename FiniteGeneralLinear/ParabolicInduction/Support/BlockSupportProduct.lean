module

public import FiniteGeneralLinear.ParabolicInduction.Support.CuspidalSupportDegree

/-!
# Support additivity with empty blocks

## References

- Carmon2023, Theorem 3.18, Proposition 3.22, Definition 3.23 and
Corollaries 3.25–3.27 (cuspidal
  supports and homogeneous factorization); Math738Lectures, Chapter 4, section on cuspidal
  representations.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.BlockDecomposition

variable {F k : Type*} [Field F] [Finite F] [Field k] [CharZero k] [IsAlgClosed k]
  {n : ℕ} (D : BlockDecomposition n) {V : Fin D.length → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, Module.Finite k (V i)]
  {W : Type*} [AddCommGroup W] [Module k W] [Module.Finite k W]

/-- The support formula for arbitrary ordered decompositions, with empty blocks omitted. -/
theorem cuspidalSupport_of_constituent
    (π : ∀ i, Representation k (GeneralLinear (D.size i) F) (V i))
    [∀ i, Representation.IsIrreducible (π i)]
    (ρ : Representation k (GeneralLinear n F) W) [Representation.IsIrreducible ρ]
    (hρ : IsSubrepresentation ρ (D.induction (externalTensorFamily π))) :
    cuspidalSupport ρ = ∑ i, cuspidalSupport (π i) := by
  classical
  let N := D.normalization
  have hi (i) : Representation.IsIrreducible (N.factors π i) :=
    (irreducible_comp_groupEquiv_iff (generalLinearCongr (N.size_eq i)) (π (N.label i))).mp
      inferInstance
  have hnorm := hρ.trans (IsSubrepresentation.of_equiv (N.productInductionEquiv π))
  rw [cuspidalSupport_of_parabolic_constituent N.composition (N.factors π) ρ hnorm]
  have hz (j) (hj : ¬ 0 < D.size j) : cuspidalSupport (π j) = 0 :=
    (cuspidalSupport_eq_zero_iff (π j)).mpr (Nat.eq_zero_of_not_pos hj)
  calc
    ∑ i, cuspidalSupport (N.factors π i) = ∑ i, cuspidalSupport (π (N.label i)) := by
      apply Finset.sum_congr rfl
      intro i _
      let : Representation.IsIrreducible ((π (N.label i)).comp
          (generalLinearCongr (N.size_eq i)).toMonoidHom) := hi i
      exact cuspidalSupport_degree_transport (N.size_eq i) (π (N.label i))
    _ = ∑ j : {j // 0 < D.size j}, cuspidalSupport (π j.val) :=
      Equiv.sum_comp N.positiveLabels (fun j : {j // 0 < D.size j} => cuspidalSupport (π j.val))
    _ = ∑ j ∈ Finset.univ.filter (fun j => 0 < D.size j), cuspidalSupport (π j) :=
      (Finset.sum_subtype (Finset.univ.filter (fun j : Fin D.length => 0 < D.size j))
        (fun j => by simp) (fun j => cuspidalSupport (π j))).symm
    _ = ∑ j, cuspidalSupport (π j) := by
      apply Finset.sum_filter_of_ne
      intro j _ hj
      by_contra h
      exact hj (hz j h)

/-- A nonzero induction multiplicity yields the same support formula. -/
theorem cuspidalSupport_of_induction_multiplicity_ne_zero
    (π : ∀ i, Representation k (GeneralLinear (D.size i) F) (V i))
    [∀ i, Representation.IsIrreducible (π i)]
    (ρ : Representation k (GeneralLinear n F) W) [Representation.IsIrreducible ρ]
    (hρ : Module.finrank k (ρ.IntertwiningMap (D.induction (externalTensorFamily π))) ≠ 0) :
    cuspidalSupport ρ = ∑ i, cuspidalSupport (π i) := by
  obtain ⟨A, hA⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k)
    (M := ρ.IntertwiningMap (D.induction (externalTensorFamily π)))).mp (Nat.pos_of_ne_zero hρ)
  exact D.cuspidalSupport_of_constituent π ρ
    ⟨A, (Representation.IsIrreducible.injective_or_eq_zero A).resolve_right hA⟩

end FiniteGeneralLinear.BlockDecomposition
