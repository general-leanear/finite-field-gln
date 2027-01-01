module

public import FiniteGeneralLinear.ParabolicInduction.CuspidalData.CuspidalPowerData
public import Mathlib.Data.Multiset.Fintype

/-!
# Realizing multisets as cuspidal inducing data
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F k : Type*} [Field F] [Finite F] [Field k] [CharZero k] [IsAlgClosed k]

/-- Every multiset of positive cuspidal classes can be used as inducing data.

Reference: Carmon2023, §5.1, branching tables (5.1)–(5.2), and
Lemmas 5.2–5.4 (cuspidal Speh and
Steinberg induction).
-/
theorem exists_cuspidalData_of_multiset (S : Multiset (GeneralLinearIrreducible F k))
    (hp : ∀ c ∈ S, 0 < c.1) (hc : ∀ c ∈ S, IsCuspidal c.2.representation)
    (n : ℕ) (hn : (S.map Sigma.fst).sum = n) :
    ∃ D : CuspidalData F k n, D.classes = S := by
  classical
  let e := (Fintype.equivFin S).symm
  let c : Fin (Fintype.card S) → GeneralLinearIrreducible F k := fun i => (e i : S)
  have hm : familyMultiset c = S := by
    calc
      familyMultiset c = familyMultiset (fun x : S => (x : GeneralLinearIrreducible F k)) :=
        (show LabelMatching c (fun x : S => (x : GeneralLinearIrreducible F k)) from
          ⟨e, fun _ => rfl⟩).multiset_eq
      _ = S := Multiset.map_univ_coe S
  have hs : ∑ i, (c i).1 = n := by
    rw [← hm] at hn
    change (Finset.univ.val.map (fun i => (c i).1)).sum = n
    simpa only [familyMultiset, Multiset.map_map, Function.comp_def] using hn
  let B : BlockDecomposition n :=
    { length := Fintype.card S
      size i := (c i).1
      coordinates := Fintype.equivFinOfCardEq (by simpa using hs) }
  let D : CuspidalData F k n :=
    { blocks := B
      positive i := hp _ (Multiset.coe_mem (x := e i))
      characters i := (c i).2
      cuspidal i := hc _ (Multiset.coe_mem (x := e i)) }
  refine ⟨D, ?_⟩
  rw [D.classes_eq_raw]
  exact hm

end FiniteGeneralLinear
