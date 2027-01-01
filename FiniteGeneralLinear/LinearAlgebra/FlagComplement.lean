module

public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Complements compatible with a finite flag

A fixed subspace has a complement that splits every stage of a finite
increasing flag. Build disjoint complements inside the flag stages in order,
extending the previous complement at each step, and then extend the last one
to a complement in the ambient vector space. This allows maps on a quotient
to lift while preserving the original flag, rather than only its image.
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {E W : Type*} [DivisionRing E] [AddCommGroup W] [Module E W]

/-- Build a subspace disjoint from `C` inside an upper bound for the flag,
covering each flag stage modulo `C`. -/
private theorem exists_disjoint_flag_cover (r : ℕ) (C : Submodule E W) :
    ∀ (S : Submodule E W) (F : Fin r → Submodule E W), Monotone F →
      (∀ i, F i ≤ S) →
      ∃ T : Submodule E W, T ≤ S ∧ Disjoint T C ∧
        ∀ i, F i ≤ C ⊔ (F i ⊓ T) := by
  classical
  induction r with
  | zero =>
    intro S F _ _
    exact ⟨⊥, bot_le, disjoint_bot_left, fun i => Fin.elim0 i⟩
  | succ r ih =>
    intro S F hF hFS
    let D := F (Fin.last r)
    let F' : Fin r → Submodule E W := fun i => F i.castSucc
    have hF' : Monotone F' := fun _ _ h => hF h
    have hF'D (i : Fin r) : F' i ≤ D := hF (Fin.le_last i.castSucc)
    obtain ⟨P, hPD, hPC, hPF⟩ := ih D F' hF' hF'D
    have hd : Disjoint (P.comap D.subtype) (C.comap D.subtype) := by
      apply Submodule.disjoint_def.mpr
      intro x hxP hxC
      apply Subtype.ext
      exact (Submodule.disjoint_def.mp hPC) x.val hxP hxC
    obtain ⟨Q, hPQ, hQC⟩ := hd.exists_isCompl
    let T := Q.map D.subtype
    have hTD : T ≤ D := by
      rintro x ⟨y, _, rfl⟩
      exact y.property
    have hPT : P ≤ T := by
      intro x hx
      exact ⟨⟨x, hPD hx⟩, hPQ hx, rfl⟩
    have hTC : Disjoint T C := by
      apply Submodule.disjoint_def.mpr
      rintro x ⟨y, hy, rfl⟩ hxC
      have hz := (Submodule.disjoint_def.mp hQC.disjoint) y hy hxC
      exact congrArg Subtype.val hz
    refine ⟨T, hTD.trans (hFS (Fin.last r)), hTC, ?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro x hx
      have hx' : (⟨x, hx⟩ : D) ∈ Q ⊔ C.comap D.subtype := by
        rw [hQC.codisjoint.eq_top]
        trivial
      obtain ⟨t, ht, c, hc, htc⟩ := Submodule.mem_sup.mp hx'
      refine Submodule.mem_sup.mpr ⟨c.val, hc, t.val, ?_, ?_⟩
      · exact ⟨t.property, ⟨t, ht, rfl⟩⟩
      · simpa only [Submodule.coe_add, add_comm] using congrArg Subtype.val htc
    · exact (hPF j).trans (sup_le_sup_left (inf_le_inf_left (F' j) hPT) C)

/-- A subspace admits a complement splitting every stage of a finite
increasing flag. No finite-dimensionality assumption is needed. -/
theorem exists_isCompl_splitting_flag (C : Submodule E W) {r : ℕ}
    (F : Fin r → Submodule E W) (hF : Monotone F) :
    ∃ T : Submodule E W, IsCompl C T ∧
      ∀ i, F i = (F i ⊓ C) ⊔ (F i ⊓ T) := by
  obtain ⟨P, _, hPC, hPF⟩ := exists_disjoint_flag_cover r C ⊤ F hF (fun _ => le_top)
  obtain ⟨T, hPT, hTC⟩ := hPC.exists_isCompl
  refine ⟨T, hTC.symm, ?_⟩
  intro i
  apply le_antisymm
  · intro x hx
    have hcover : F i ≤ C ⊔ (F i ⊓ T) :=
      (hPF i).trans (sup_le_sup_left (inf_le_inf_left (F i) hPT) C)
    obtain ⟨c, hc, t, ht, hct⟩ := Submodule.mem_sup.mp (hcover hx)
    refine Submodule.mem_sup.mpr ⟨c, ⟨?_, hc⟩, t, ht, hct⟩
    have he : c = x - t := (eq_sub_iff_add_eq).mpr hct
    rw [he]
    exact (F i).sub_mem hx ht.1
  · exact sup_le inf_le_left inf_le_left

end FiniteGeneralLinear
