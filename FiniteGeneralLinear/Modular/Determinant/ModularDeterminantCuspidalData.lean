module

public import FiniteGeneralLinear.Modular.Determinant.ModularDeterminantInduction
public import FiniteGeneralLinear.Modular.CuspidalData.ModularCuspidalData
public import FiniteGeneralLinear.Modular.CuspidalData.ModularCuspidalJacquet
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorEquivalences

/-!
# Cuspidal inducing data for a determinant character

The determinant character of `GL n` occurs in the induction of `n` copies of
the corresponding character of `GL 1`. These copies are cuspidal, including
over coefficient fields of arbitrary characteristic. We construct the actual
inducing data and compute its multiset of isomorphism classes. This existence
statement does not assert uniqueness of modular cuspidal support.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F k : Type*} [Field F] [Field k]

/-- The `n` rank-one determinant characters as cuspidal inducing data. -/
def rankOneDeterminantData (n : ℕ) (α : Fˣ →* kˣ) : ModularCuspidalData F k n := by
  let B := BlockDecomposition.ofComposition (Composition.ones n)
  have hs (i : Fin B.length) : B.size i = 1 := by
    change (List.replicate n 1).get i = 1
    exact List.getElem_replicate i.isLt
  let f (i : Fin B.length) := characterRepresentation (determinantCharacter α (B.size i))
  let c (i : Fin B.length) := IrreducibleRepresentationClass.ofRepresentation (f i)
  have hc (i : Fin B.length) : IsCuspidal (c i).representation := by
    have hd {m : ℕ} (ρ : Representation k (GeneralLinear m F) k) (hm : m = 1) :
        IsCuspidal ρ := by
      subst m
      exact isCuspidal_degree_one ρ
    have hf : IsCuspidal (f i) := hd (f i) (hs i)
    obtain ⟨e⟩ := (IrreducibleRepresentationClass.ofRepresentation_eq_iff
      (f i) (c i).representation).mp
        (IrreducibleRepresentationClass.ofRepresentation_representation (c i)).symm
    exact hf.of_equiv e
  exact ⟨B, fun i => by rw [hs i]; decide, c, hc⟩

/-- The chosen representative of each factor is equivalent to the character. -/
private def rankOneDeterminantFactorEquiv (n : ℕ) (α : Fˣ →* kˣ)
    (i : Fin (rankOneDeterminantData n α).blocks.length) :
    (characterRepresentation
      (determinantCharacter α ((rankOneDeterminantData n α).blocks.size i))).Equiv
      ((rankOneDeterminantData n α).factor i) := by
  let c := (rankOneDeterminantData n α).factors i
  apply Classical.choice
  apply (IrreducibleRepresentationClass.ofRepresentation_eq_iff _ _).mp
  exact (IrreducibleRepresentationClass.ofRepresentation_representation c).symm

/-- The determinant character embeds in the induction of the rank-one data. -/
theorem rankOneDeterminantData_isSubrepresentation (n : ℕ) (α : Fˣ →* kˣ) :
    IsSubrepresentation (characterRepresentation (determinantCharacter α n))
      (rankOneDeterminantData n α).induced := by
  let D := rankOneDeterminantData n α
  let B := D.blocks
  let e := externalTensorFamilyEquiv (fun i => rankOneDeterminantFactorEquiv n α i)
  let eP := representationCompEquiv B.projection e
  let eI := coindEquiv B.parabolic.subtype eP
  exact (determinant_isSubrepresentation_tensor_induction B α).trans
    (IsSubrepresentation.of_equiv eI)

/-- The determinant character occurs as a subquotient of the induction of
the rank-one data. -/
theorem rankOneDeterminantData_supports (n : ℕ) (α : Fˣ →* kˣ) :
    (rankOneDeterminantData n α).Supports
      (characterRepresentation (determinantCharacter α n)) :=
  (rankOneDeterminantData_isSubrepresentation n α).isSubquotient

/-- The isomorphism class of a character of the rank-one general linear group. -/
def modularRankOneCharacterClass (α : Fˣ →* kˣ) :
    Σ n, IrreducibleRepresentationClass k (GeneralLinear n F) :=
  ⟨1, IrreducibleRepresentationClass.ofRepresentation
    (characterRepresentation (determinantCharacter α 1))⟩

/-- The inducing classes are exactly `n` copies of the rank-one character. -/
theorem rankOneDeterminantData_classes (n : ℕ) (α : Fˣ →* kˣ) :
    (rankOneDeterminantData n α).classes =
      n • ({modularRankOneCharacterClass α} :
        Multiset (Σ n, IrreducibleRepresentationClass k (GeneralLinear n F))) := by
  let D := rankOneDeterminantData n α
  have hs (i : Fin D.blocks.length) : D.blocks.size i = 1 := by
    change (List.replicate n 1).get i = 1
    exact List.getElem_replicate i.isLt
  let label : ℕ → (Σ n, IrreducibleRepresentationClass k (GeneralLinear n F)) :=
    fun m => ⟨m, IrreducibleRepresentationClass.ofRepresentation
      (characterRepresentation (determinantCharacter α m))⟩
  have he (i : Fin D.blocks.length) :
      (⟨D.blocks.size i, D.factors i⟩ :
        Σ n, IrreducibleRepresentationClass k (GeneralLinear n F)) =
        modularRankOneCharacterClass α := by
    change label (D.blocks.size i) = label 1
    rw [hs i]
  change familyMultiset (fun i =>
    (⟨D.blocks.size i, D.factors i⟩ :
      Σ n, IrreducibleRepresentationClass k (GeneralLinear n F))) = _
  rw [familyMultiset_eq_sum]
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hlen : D.blocks.length = n := by
    change (List.replicate n 1).length = n
    simp
  rw [hlen]

/-- In positive degree the rank-one character occurs among these inducing
classes. -/
theorem rankOneDeterminantData_mem (n : ℕ) (α : Fˣ →* kˣ) (hn : 0 < n) :
    modularRankOneCharacterClass α ∈ (rankOneDeterminantData n α).classes := by
  rw [rankOneDeterminantData_classes]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [hm, succ_nsmul]
  simp

/-- A representation with a determinant-character quotient has the
rank-one inducing tensor product as a Jacquet quotient. -/
theorem determinantJacquet_surjection_of_quotient [Finite F] [IsAlgClosed k] {V : Type*}
    [AddCommGroup V] [Module k V] {n : ℕ} (hq : (Nat.card F : k) ≠ 0)
    (α : Fˣ →* kˣ) (ρ : Representation k (GeneralLinear n F) V)
    (T : ρ.IntertwiningMap (characterRepresentation (determinantCharacter α n)))
    (hT : Function.Surjective T) :
    let D := rankOneDeterminantData n α
    ∃ B : (D.blocks.jacquet ρ).IntertwiningMap (externalTensorFamily D.factor),
      Function.Surjective B := by
  let D := rankOneDeterminantData n α
  exact D.jacquet_surjection_of_quotient hq ρ
    (characterRepresentation (determinantCharacter α n))
    (rankOneDeterminantData_isSubrepresentation n α) T hT

end FiniteGeneralLinear
