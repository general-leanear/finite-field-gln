module

public import FiniteGeneralLinear.ParabolicInduction.CuspidalData.CuspidalMultisets
public import FiniteGeneralLinear.ParabolicInduction.Products.BlockConstituents

/-!
# Splitting cuspidal support into prescribed ordered parts

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F k : Type*} [Field F] [Finite F] [Field k] [CharZero k] [IsAlgClosed k]
  {n : ℕ} {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- Any partition of the cuspidal support can be realized by irreducible
parabolic inducing factors, in the specified order.
-/
theorem exists_inducing_factors_of_support_partition
    (ρ : Representation k (GeneralLinear n F) V) [Representation.IsIrreducible ρ]
    (B : BlockDecomposition n) (S : Fin B.length → Multiset (GeneralLinearIrreducible F k))
    (hs : ∑ i, S i = cuspidalSupport ρ)
    (hd : ∀ i, ((S i).map Sigma.fst).sum = B.size i) :
    ∃ χ : ∀ i, IrreducibleCharacter k (GeneralLinear (B.size i) F),
      IsSubrepresentation ρ (B.induction (externalTensorFamily (fun i => (χ i).representation))) ∧
      ∀ i, cuspidalSupport (χ i).representation = S i := by
  have hm (i) {c} (hc : c ∈ S i) : c ∈ cuspidalSupport ρ := by
    rw [← hs]
    exact Multiset.mem_of_le
      (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)) hc
  have hex (i) : ∃ D : CuspidalData F k (B.size i), D.classes = S i :=
    exists_cuspidalData_of_multiset (S i)
      (fun c hc => degree_pos_of_mem_cuspidalSupport ρ (hm i hc))
      (fun c hc => isCuspidal_of_mem_cuspidalSupport ρ (hm i hc)) (B.size i) (hd i)
  choose D hD using hex
  obtain ⟨C, hC⟩ := exists_cuspidal_inducing_data ρ
  have he : (CuspidalData.refine B D).classes = C.classes := by
    rw [CuspidalData.classes_refine]
    simp_rw [hD]
    exact hs.trans (cuspidalSupport_eq ρ C hC)
  let M := InducedSpace (k := k) (V := PiTensorProduct k (fun i => (D i).Space)) B.parabolic
    ((externalTensorFamily (fun i => (D i).induced)).comp B.projection)
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  let : Module k M := M.module
  have hstage : IsSubrepresentation (V := V) (W := M) ρ
      (B.induction (externalTensorFamily (fun i => (D i).induced))) :=
    IsSubrepresentation.trans (U := V) (V := (CuspidalData.refine B D).Space) (W := M)
      (IsSubrepresentation.trans (U := V) (V := C.Space)
        (W := (CuspidalData.refine B D).Space) hC
        (IsSubrepresentation.of_equiv (V := C.Space) (W := (CuspidalData.refine B D).Space)
          (C.equivOfClassesEq _ he.symm)))
      (IsSubrepresentation.of_equiv (V := (CuspidalData.refine B D).Space) (W := M)
        (CuspidalData.refinementEquiv B D).symm)
  obtain ⟨χ, hρ, hχ⟩ := B.exists_irreducible_inducing_constituents
    (V := fun i => (D i).Space) (W := V) _ ρ hstage
  exact ⟨χ, hρ, fun i => (cuspidalSupport_eq (χ i).representation (D i) (hχ i)).trans (hD i)⟩

omit [Finite F] [CharZero k] [IsAlgClosed k] in
/-- The representation chosen for an irreducible character has that character as its
degree-labelled class. -/
@[simp]
theorem generalLinearIrreducibleClass_representation
    (χ : IrreducibleCharacter k (GeneralLinear n F)) :
    generalLinearIrreducibleClass χ.representation =
      (⟨n, χ⟩ : GeneralLinearIrreducible F k) := by
  apply congrArg (Sigma.mk n)
  apply Subtype.ext
  exact IrreducibleCharacter.representation_character χ

/-- An irreducible with singleton support is the cuspidal representation itself. -/
theorem class_eq_of_cuspidalSupport_singleton
    (ρ : Representation k (GeneralLinear n F) V) [Representation.IsIrreducible ρ]
    (c : GeneralLinearIrreducible F k) (hc : cuspidalSupport ρ = {c}) :
    generalLinearIrreducibleClass ρ = c := by
  have hmem : c ∈ cuspidalSupport ρ := by rw [hc]; simp
  have hp := degree_pos_of_mem_cuspidalSupport ρ hmem
  have hcus := isCuspidal_of_mem_cuspidalSupport ρ hmem
  have hn : c.1 = n := by
    have h := cuspidalSupport_degree_sum ρ
    simpa only [hc, Multiset.map_singleton, Multiset.sum_singleton] using h
  obtain ⟨m, χ⟩ := c
  dsimp only at hn
  subst m
  let D := CuspidalData.single hp χ hcus
  have hD : D.classes = {⟨n, χ⟩} := by
    rw [D.classes_eq_raw]
    change familyMultiset (fun _ : Fin 1 => (⟨n, χ⟩ : GeneralLinearIrreducible F k)) = _
    rw [familyMultiset_eq_sum]
    simp
  obtain ⟨C, hC⟩ := exists_cuspidal_inducing_data ρ
  have he : C.classes = D.classes :=
    (cuspidalSupport_eq ρ C hC).symm.trans (hc.trans hD.symm)
  obtain ⟨e⟩ := (representation_equiv_iff_character_eq (V := D.Space)
    (W := Fin χ.dimension → k) D.induced χ.representation).mpr (by
      erw [CuspidalData.single_character, IrreducibleCharacter.representation_character])
  have hsub := IsSubrepresentation.trans (U := V) (V := D.Space) (W := Fin χ.dimension → k)
    (IsSubrepresentation.trans (U := V) (V := C.Space) (W := D.Space) hC
      (IsSubrepresentation.of_equiv (V := C.Space) (W := D.Space) (C.equivOfClassesEq D he)))
    (IsSubrepresentation.of_equiv (V := D.Space) (W := Fin χ.dimension → k) e)
  rw [← generalLinearIrreducibleClass_representation χ]
  apply (generalLinearIrreducibleClass_eq_iff _ _).mpr
  exact ⟨rfl, hsub.nonempty_equiv⟩

/-- Supports of cardinality at most one determine the irreducible class. -/
theorem class_eq_of_small_support {m : ℕ} {W : Type*}
    [AddCommGroup W] [Module k W] [Module.Finite k W]
    (ρ : Representation k (GeneralLinear n F) V)
    (σ : Representation k (GeneralLinear m F) W)
    [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ]
    (he : cuspidalSupport ρ = cuspidalSupport σ) (hc : (cuspidalSupport ρ).card ≤ 1) :
    generalLinearIrreducibleClass ρ = generalLinearIrreducibleClass σ := by
  by_cases hz : cuspidalSupport ρ = 0
  · have hn := (cuspidalSupport_eq_zero_iff ρ).mp hz
    have hm := (cuspidalSupport_eq_zero_iff σ).mp (he.symm.trans hz)
    subst n
    subst m
    let : IsMulCommutative (GeneralLinear 0 F) :=
      IsMulCommutative.of_comm (fun _ _ => Subsingleton.elim _ _)
    apply (generalLinearIrreducibleClass_eq_iff _ _).mpr
    refine ⟨rfl, (irreducible_equiv_iff_character_eq ρ σ).mpr ?_⟩
    funext g
    rw [Subsingleton.elim g 1, Representation.char_one, Representation.char_one,
      Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative ρ,
      Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative σ]
  · have hcard : (cuspidalSupport ρ).card = 1 := by
      have hp := Multiset.card_pos.mpr hz
      omega
    obtain ⟨c, hc⟩ := Multiset.card_eq_one.mp hcard
    exact (class_eq_of_cuspidalSupport_singleton ρ c hc).trans
      (class_eq_of_cuspidalSupport_singleton σ c (he.symm.trans hc)).symm

end FiniteGeneralLinear
