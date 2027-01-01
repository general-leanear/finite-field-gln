module

public import FiniteGeneralLinear.LinearAlgebra.FlagComplement
public import Mathlib.LinearAlgebra.Projection

/-!
# Extending a subspace automorphism while preserving a flag

An automorphism of `C` preserving its intersections with a finite increasing
flag extends to an automorphism of the ambient space preserving that flag.
Choose a complement to `C` splitting all flag stages and act as the identity
on this complement. The extension induces the identity modulo `C`; this
extra property controls its adjoint in the classical-group flag arguments.
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {E W : Type*} [DivisionRing E] [AddCommGroup W] [Module E W]

/-- A subspace automorphism preserving all intersections with a finite flag
extends to an ambient automorphism preserving every flag stage and inducing
the identity modulo the subspace. -/
theorem exists_linearEquiv_extending_preserving_flag_mod_subspace (C : Submodule E W) {r : ℕ}
    (F : Fin r → Submodule E W) (hF : Monotone F) (a : C ≃ₗ[E] C)
    (ha : ∀ i (c : C), c.val ∈ F i → (a c).val ∈ F i) :
    ∃ e : W ≃ₗ[E] W, (∀ c : C, e c.val = (a c).val) ∧
      (∀ i x, x ∈ F i → e x ∈ F i) ∧ ∀ x, e x - x ∈ C := by
  obtain ⟨T, hCT, hsplit⟩ := exists_isCompl_splitting_flag C F hF
  let q := C.prodEquivOfIsCompl T hCT
  let e : W ≃ₗ[E] W := q.symm.trans ((a.prodCongr (LinearEquiv.refl E T)).trans q)
  have heC (c : C) : e c.val = (a c).val := by
    change q ((a.prodCongr (LinearEquiv.refl E T)) (q.symm c.val)) = (a c).val
    rw [Submodule.prodEquivOfIsCompl_symm_apply_left]
    change (a c).val + (0 : T).val = (a c).val
    exact add_zero _
  have heT (t : T) : e t.val = t.val := by
    change q ((a.prodCongr (LinearEquiv.refl E T)) (q.symm t.val)) = t.val
    rw [Submodule.prodEquivOfIsCompl_symm_apply_right]
    change (a 0).val + t.val = t.val
    rw [map_zero]
    exact zero_add _
  refine ⟨e, heC, ?_, ?_⟩
  · intro i x hx
    rw [hsplit i] at hx
    obtain ⟨c, hc, t, ht, hct⟩ := Submodule.mem_sup.mp hx
    have he : x = c + t := hct.symm
    rw [he, map_add, heC ⟨c, hc.2⟩, heT ⟨t, ht.2⟩]
    exact (F i).add_mem (ha i ⟨c, hc.2⟩ hc.1) ht.1
  · intro x
    have hx : x ∈ C ⊔ T := by rw [hCT.codisjoint.eq_top]; trivial
    obtain ⟨c, hc, t, ht, hct⟩ := Submodule.mem_sup.mp hx
    rw [← hct, map_add, heC ⟨c, hc⟩, heT ⟨t, ht⟩]
    have he : (a ⟨c, hc⟩).val + t - (c + t) = (a ⟨c, hc⟩).val - c := by abel
    rw [he]
    exact C.sub_mem (a ⟨c, hc⟩).property hc

/-- A subspace automorphism preserving all intersections with a finite flag
extends to an ambient automorphism preserving every flag stage. -/
theorem exists_linearEquiv_extending_preserving_flag (C : Submodule E W) {r : ℕ}
    (F : Fin r → Submodule E W) (hF : Monotone F) (a : C ≃ₗ[E] C)
    (ha : ∀ i (c : C), c.val ∈ F i → (a c).val ∈ F i) :
    ∃ e : W ≃ₗ[E] W, (∀ c : C, e c.val = (a c).val) ∧
      ∀ i x, x ∈ F i → e x ∈ F i := by
  obtain ⟨e, he, hflag, _⟩ := exists_linearEquiv_extending_preserving_flag_mod_subspace C F hF a ha
  exact ⟨e, he, hflag⟩

end FiniteGeneralLinear
