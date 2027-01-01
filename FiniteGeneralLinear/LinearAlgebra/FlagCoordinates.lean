module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.BlockFlags
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.FinCases

/-!
# Coordinates adapted to a two-step flag

Choose a complement to `I` inside `Q`, and a complement to `Q` in the
ambient vector space. Bases of the three resulting summands give an
ordered block basis in which `I` and `Q` are the first two coordinate-flag
stages. Empty summands are retained, so the construction also covers equal
stages and the zero space.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {E W : Type*} [Field E] [AddCommGroup W] [Module E W] [Module.Finite E W]

/-- Every nested pair of subspaces has a three-block coordinate basis,
allowing zero-sized blocks, identifying the subspaces with the first two
coordinate-flag stages. -/
theorem exists_basis_twoStepFlag_coordinates (I Q : Submodule E W) (hIQ : I ≤ Q) :
    ∃ D : BlockDecomposition (Module.finrank E W), ∃ hD : D.length = 3,
      ∃ b : Module.Basis (Fin (Module.finrank E W)) E W,
        (∀ x, x ∈ I ↔ b.equivFun x ∈ D.coordinateFlag (Fin.cast hD.symm 0)) ∧
        ∀ x, x ∈ Q ↔ b.equivFun x ∈ D.coordinateFlag (Fin.cast hD.symm 1) := by
  let I' := I.comap Q.subtype
  obtain ⟨J, hIJ⟩ := I'.exists_isCompl
  obtain ⟨K, hQK⟩ := Q.exists_isCompl
  let c : I' ≃ₗ[E] I := Submodule.comapSubtypeEquivOfLe hIQ
  let inner : (I × J) ≃ₗ[E] Q :=
    (c.symm.prodCongr (LinearEquiv.refl E J)).trans (I'.prodEquivOfIsCompl J hIJ)
  let outer := Q.prodEquivOfIsCompl K hQK
  let e : ((I × J) × K) ≃ₗ[E] W :=
    (inner.prodCongr (LinearEquiv.refl E K)).trans outer
  have he (i : I) (j : J) (k : K) : e ((i, j), k) = i.val + j.val.val + k.val := rfl
  have hI (x : W) : x ∈ I ↔ (e.symm x).1.2 = 0 ∧ (e.symm x).2 = 0 := by
    constructor
    · intro hx
      have hx' : e ((⟨x, hx⟩, 0), 0) = x := by rw [he]; simp
      rw [← hx', e.symm_apply_apply]
      exact ⟨rfl, rfl⟩
    · rintro ⟨hj, hk⟩
      have hx : x = e ((e.symm x).1, (e.symm x).2) := (e.apply_symm_apply x).symm
      rw [hx, he, hj, hk]
      simpa only [ZeroMemClass.coe_zero, add_zero] using (e.symm x).1.1.property
  have hQ (x : W) : x ∈ Q ↔ (e.symm x).2 = 0 := by
    constructor
    · intro hx
      obtain ⟨p, hp⟩ := inner.surjective ⟨x, hx⟩
      have hx' : e (p, 0) = x := by
        change (inner p).val + 0 = x
        rw [hp]
        exact add_zero x
      rw [← hx', e.symm_apply_apply]
    · intro hk
      have hx : x = e ((e.symm x).1, (e.symm x).2) := (e.apply_symm_apply x).symm
      rw [hx, he, hk]
      simp only [ZeroMemClass.coe_zero, add_zero]
      exact Q.add_mem (hIQ (e.symm x).1.1.property) (e.symm x).1.2.val.property
  let r := Module.finrank E I
  let s := Module.finrank E J
  let t := Module.finrank E K
  let size : Fin 3 → ℕ := Fin.cases r (Fin.cases s (fun _ => t))
  let idx : (Σ i : Fin 3, Fin (size i)) ≃ ((Fin r ⊕ Fin s) ⊕ Fin t) :=
    { toFun := fun z => (show Fin (size z.1) → ((Fin r ⊕ Fin s) ⊕ Fin t) from
        Fin.cases (fun a => Sum.inl (Sum.inl a))
          (fun j => Fin.cases (fun a => Sum.inl (Sum.inr a))
            (fun _ a => Sum.inr a) j) z.1) z.2
      invFun := by
        rintro ((a | a) | a)
        · exact ⟨0, a⟩
        · exact ⟨1, a⟩
        · exact ⟨2, a⟩
      left_inv := by rintro ⟨i, a⟩; fin_cases i <;> rfl
      right_inv := by rintro ((a | a) | a) <;> rfl }
  have hdim : r + s + t = Module.finrank E W := by
    simpa only [r, s, t, Module.finrank_prod] using e.finrank_eq
  let flat : ((Fin r ⊕ Fin s) ⊕ Fin t) ≃ Fin (Module.finrank E W) :=
    ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin t))).trans finSumFinEquiv).trans
      (finCongr hdim)
  let coords := idx.trans flat
  let D : BlockDecomposition (Module.finrank E W) := ⟨3, size, coords⟩
  let bI := Module.finBasis E I
  let bJ := Module.finBasis E J
  let bK := Module.finBasis E K
  let b := ((((bI.prod bJ).prod bK).map e).reindex flat)
  have hi (i : Fin 3) (a : Fin (size i)) : D.index (coords ⟨i, a⟩) = i :=
    D.index_coordinates i a
  have hc₁ (x : W) (a : Fin s) : b.repr x (coords ⟨1, a⟩) = bJ.repr (e.symm x).1.2 a := by
    change (((bI.prod bJ).prod bK).map e).repr x (flat.symm (flat (Sum.inl (Sum.inr a)))) = _
    rw [flat.symm_apply_apply]
    rfl
  have hc₂ (x : W) (a : Fin t) : b.repr x (coords ⟨2, a⟩) = bK.repr (e.symm x).2 a := by
    change (((bI.prod bJ).prod bK).map e).repr x (flat.symm (flat (Sum.inr a))) = _
    rw [flat.symm_apply_apply]
    rfl
  refine ⟨D, rfl, b, ?_, ?_⟩
  · intro x
    rw [hI]
    change ((e.symm x).1.2 = 0 ∧ (e.symm x).2 = 0) ↔
      ∀ y, (0 : Fin 3) < D.index y → b.repr x y = 0
    constructor
    · rintro ⟨hj, hk⟩ y hy
      obtain ⟨⟨i, a⟩, rfl⟩ := coords.surjective y
      rw [hi] at hy
      fin_cases i
      · change (0 : ℕ) < 0 at hy
        omega
      · change b.repr x (coords ⟨1, a⟩) = 0
        rw [hc₁ x a, hj]
        rw [map_zero]
        exact Finsupp.zero_apply (a := a)
      · change b.repr x (coords ⟨2, a⟩) = 0
        rw [hc₂ x a, hk]
        rw [map_zero]
        exact Finsupp.zero_apply (a := a)
    · intro hx
      constructor
      · apply bJ.repr.injective
        ext a
        rw [map_zero, Finsupp.zero_apply]
        exact (hc₁ x a).symm.trans (hx (coords ⟨1, a⟩) (by rw [hi 1 a]; decide))
      · apply bK.repr.injective
        ext a
        rw [map_zero, Finsupp.zero_apply]
        exact (hc₂ x a).symm.trans (hx (coords ⟨2, a⟩) (by rw [hi 2 a]; decide))
  · intro x
    rw [hQ]
    change (e.symm x).2 = 0 ↔ ∀ y, (1 : Fin 3) < D.index y → b.repr x y = 0
    constructor
    · intro hk y hy
      obtain ⟨⟨i, a⟩, rfl⟩ := coords.surjective y
      rw [hi] at hy
      fin_cases i
      · change (1 : ℕ) < 0 at hy
        omega
      · change (1 : ℕ) < 1 at hy
        omega
      · change b.repr x (coords ⟨2, a⟩) = 0
        rw [hc₂ x a, hk]
        rw [map_zero]
        exact Finsupp.zero_apply (a := a)
    · intro hx
      apply bK.repr.injective
      ext a
      rw [map_zero, Finsupp.zero_apply]
      exact (hc₂ x a).symm.trans (hx (coords ⟨2, a⟩) (by rw [hi 2 a]; decide))

end FiniteGeneralLinear
