module

public import FiniteGeneralLinear.Modular.Determinant.ModularDeterminantCuspidalData
public import FiniteGeneralLinear.FiniteGroup.TensorFamilies.TensorFamilyIrreducible

/-!
# Cuspidal embedding data of a determinant character

The determinant character can embed in a cuspidal parabolic induction only
when every inducing factor is its degree-one determinant character. Frobenius
reciprocity first identifies the inducing tensor product with the determinant
character of the Levi. Fixing all but one tensor coordinate then identifies
each cuspidal factor. A determinant character in degree greater than one is
not cuspidal, since every unipotent radical acts trivially on it.

The result concerns actual embeddings and works in arbitrary coefficient
characteristic over an algebraically closed field. It does not assert
uniqueness of subquotient inducing data in modular characteristic.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped TensorProduct

variable {F k : Type*} [Field F] [Field k]

/-- A determinant character is not cuspidal in degree greater than one:
the vector `1` is fixed by the unipotent radical of the complete flag. -/
theorem not_isCuspidal_determinantCharacter {n : ℕ} (α : Fˣ →* kˣ) (hn : 1 < n) :
    ¬ IsCuspidal (characterRepresentation (determinantCharacter α n)) := by
  intro hc
  have h := (isCuspidal_iff_no_fixed_vectors _).mp hc (Composition.ones n)
    (by simpa only [Composition.ones_length] using hn) (1 : k) (fun u => by
      simp [determinantCharacter, determinant_unipotent (Composition.ones n) u])
  exact one_ne_zero h

variable {r : ℕ} {G W : Fin r → Type*}
  [∀ i, Group (G i)] [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]

/-- A nonzero product-character functional on an external tensor family
restricts to a nonzero character functional in every tensor position. -/
private theorem tensorFamily_factor_character_quotient
    (ρ : ∀ i, Representation k (G i) (W i)) (χ : ∀ i, Character k (G i))
    (T : (externalTensorFamily ρ).IntertwiningMap (characterRepresentation (piCharacter χ)))
    (hT : T ≠ 0) (i : Fin r) :
    ∃ Q : (ρ i).IntertwiningMap (characterRepresentation (χ i)), Q ≠ 0 := by
  classical
  have hex : ∃ v : ∀ j, W j, T (PiTensorProduct.tprod k v) ≠ 0 := by
    by_contra! hz
    apply hT
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro t
    change T t = 0
    induction t using PiTensorProduct.induction_on with
    | smul_tprod a v => simp only [map_smul, hz v, smul_zero]
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  obtain ⟨v, hv⟩ := hex
  let Q : (ρ i).IntertwiningMap (characterRepresentation (χ i)) :=
    { toLinearMap := T.toLinearMap.comp ((PiTensorProduct.tprod k).toLinearMap v i)
      isIntertwining' g := by
        apply LinearMap.ext
        intro x
        let d : ∀ j, G j := Pi.mulSingle i g
        have he (j : Fin r) :
            ρ j (d j) (Function.update v i x j) =
              Function.update v i (ρ i g x) j := by
          by_cases hji : j = i
          · subst j
            simp [d]
          · simp [d, hji]
        have hχ : piCharacter χ d = χ i g := by
          change (∏ j, χ j (d j)) = χ i g
          rw [Finset.prod_eq_single i]
          · simp [d]
          · intro j _ hji
            simp [d, hji]
          · simp
        have h := congrArg (fun f => f (PiTensorProduct.tprod k (Function.update v i x)))
          (T.isIntertwining' d)
        change T (PiTensorProduct.map (fun j => ρ j (d j))
            (PiTensorProduct.tprod k (Function.update v i x))) = _ at h
        rw [PiTensorProduct.map_tprod] at h
        rw [show (fun j => ρ j (d j) (Function.update v i x j)) =
          Function.update v i (ρ i g x) from funext he] at h
        change T ((PiTensorProduct.tprod k) (Function.update v i (ρ i g x))) =
          (piCharacter χ d : k) * T ((PiTensorProduct.tprod k) (Function.update v i x)) at h
        change T ((PiTensorProduct.tprod k) (Function.update v i (ρ i g x))) =
          (χ i g : k) * T ((PiTensorProduct.tprod k) (Function.update v i x))
        rwa [hχ] at h }
  refine ⟨Q, ?_⟩
  intro hQ
  have h := congrArg (fun R : (ρ i).IntertwiningMap (characterRepresentation (χ i)) => R (v i)) hQ
  exact hv (by simpa [Q] using h)

variable [IsAlgClosed k] {n : ℕ} (D : ModularCuspidalData F k n) (α : Fˣ →* kˣ)

/-- If a determinant character embeds in a cuspidal induction, each inducing
factor is equivalent to the determinant character on its block. -/
theorem ModularCuspidalData.factor_equiv_determinant_of_embedding
    (hD : D.Embeds (characterRepresentation (determinantCharacter α n)))
    (i : Fin D.blocks.length) :
    Nonempty ((D.factor i).Equiv
      (characterRepresentation (determinantCharacter α (D.blocks.size i)))) := by
  obtain ⟨I, hI⟩ := hD
  have hIne : I ≠ 0 := by
    intro h
    exact one_ne_zero (hI (by simp [h]))
  let e := inductionHomEquiv (characterRepresentation (determinantCharacter α n))
    ((externalTensorFamily D.factor).comp D.blocks.projection)
  let J := e I
  have hJ : J ≠ 0 := by
    intro h
    exact hIne ((LinearEquiv.map_eq_zero_iff e).mp h)
  let L : (characterRepresentation (uniformDeterminantLeviCharacter D.blocks α)).IntertwiningMap
      (externalTensorFamily D.factor) :=
    { toLinearMap := J.toLinearMap
      isIntertwining' g := by
        have h := J.isIntertwining' (D.blocks.sectionHom g)
        have hc := DFunLike.congr_fun (D.blocks.determinantCharacter_projection α)
          (D.blocks.sectionHom g)
        simp only [MonoidHom.comp_apply, D.blocks.projection_section] at hc h
        change determinantCharacter α n (D.blocks.embedding g) =
          uniformDeterminantLeviCharacter D.blocks α g at hc
        change J.toLinearMap.comp
            (characterRepresentation (determinantCharacter α n) (D.blocks.embedding g)) =
          (externalTensorFamily D.factor g).comp J.toLinearMap at h
        have hc' : characterRepresentation (determinantCharacter α n) (D.blocks.embedding g) =
            characterRepresentation (uniformDeterminantLeviCharacter D.blocks α) g := by
          apply LinearMap.ext
          intro a
          simp only [characterRepresentation_apply, hc]
        rw [hc'] at h
        exact h }
  have hL : L ≠ 0 := by
    intro h
    apply hJ
    apply Representation.IntertwiningMap.ext
    exact congrArg (fun Q : (characterRepresentation
      (uniformDeterminantLeviCharacter D.blocks α)).IntertwiningMap
        (externalTensorFamily D.factor) => Q.toLinearMap) h
  let : Representation.IsIrreducible (externalTensorFamily D.factor) :=
    externalTensorFamily_irreducible D.factor
  let eL := L.ofBijective
    ⟨(Representation.IsIrreducible.injective_or_eq_zero L).resolve_right hL,
      (Representation.IsIrreducible.surjective_or_eq_zero L).resolve_right hL⟩
  obtain ⟨Q, hQ⟩ := tensorFamily_factor_character_quotient D.factor
    (fun j => determinantCharacter α (D.blocks.size j)) eL.symm.toIntertwiningMap
    (by
      intro h
      have h1 := congrArg (fun T : (externalTensorFamily D.factor).IntertwiningMap
        (characterRepresentation (uniformDeterminantLeviCharacter D.blocks α)) =>
          T (eL (1 : k))) h
      change eL.toLinearEquiv.symm (eL.toLinearEquiv (1 : k)) = 0 at h1
      rw [LinearEquiv.symm_apply_apply] at h1
      exact one_ne_zero h1) i
  exact ⟨Q.ofBijective
    ⟨(Representation.IsIrreducible.injective_or_eq_zero Q).resolve_right hQ,
      (Representation.IsIrreducible.surjective_or_eq_zero Q).resolve_right hQ⟩⟩

/-- Cuspidality forces every block of embedding data for a determinant
character to have degree one. -/
theorem ModularCuspidalData.size_eq_one_of_determinant_embedding
    (hD : D.Embeds (characterRepresentation (determinantCharacter α n)))
    (i : Fin D.blocks.length) : D.blocks.size i = 1 := by
  obtain ⟨e⟩ := D.factor_equiv_determinant_of_embedding α hD i
  have hc := (D.cuspidal i).of_equiv e
  have hle : D.blocks.size i ≤ 1 := by
    by_contra! h
    exact not_isCuspidal_determinantCharacter α h hc
  exact Nat.le_antisymm hle (D.positive i)

/-- All cuspidal embedding data of a determinant character have the same
classes as the rank-one data, including in modular characteristic. -/
theorem ModularCuspidalData.classes_eq_rankOne_of_determinant_embedding
    (hD : D.Embeds (characterRepresentation (determinantCharacter α n))) :
    D.classes = (rankOneDeterminantData n α).classes := by
  have hs := D.size_eq_one_of_determinant_embedding α hD
  have hlabel (i : Fin D.blocks.length) :
      (⟨D.blocks.size i, D.factors i⟩ :
        Σ m, IrreducibleRepresentationClass k (GeneralLinear m F)) =
          modularRankOneCharacterClass α := by
    have hc : D.factors i = IrreducibleRepresentationClass.ofRepresentation
        (characterRepresentation (determinantCharacter α (D.blocks.size i))) := by
      rw [← IrreducibleRepresentationClass.ofRepresentation_representation (D.factors i)]
      exact (IrreducibleRepresentationClass.ofRepresentation_eq_iff _ _).mpr
        (D.factor_equiv_determinant_of_embedding α hD i)
    calc
      _ = ⟨D.blocks.size i, IrreducibleRepresentationClass.ofRepresentation
          (characterRepresentation (determinantCharacter α (D.blocks.size i)))⟩ :=
        congrArg (Sigma.mk (D.blocks.size i)) hc
      _ = modularRankOneCharacterClass α := congrArg (fun m =>
        (⟨m, IrreducibleRepresentationClass.ofRepresentation
          (characterRepresentation (determinantCharacter α m))⟩ :
            Σ m, IrreducibleRepresentationClass k (GeneralLinear m F))) (hs i)
  have hlen : D.blocks.length = n := by
    have h := Fintype.card_congr D.blocks.coordinates
    simpa only [Fintype.card_sigma, Fintype.card_fin, hs, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one] using h
  rw [rankOneDeterminantData_classes]
  change familyMultiset (fun i =>
    (⟨D.blocks.size i, D.factors i⟩ :
      Σ m, IrreducibleRepresentationClass k (GeneralLinear m F))) = _
  rw [familyMultiset_eq_sum]
  simp_rw [hlabel]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hlen]

/-- In positive degree, the corresponding rank-one character belongs to
every cuspidal embedding datum of a determinant character. -/
theorem ModularCuspidalData.rankOne_mem_of_determinant_embedding
    (hD : D.Embeds (characterRepresentation (determinantCharacter α n))) (hn : 0 < n) :
    modularRankOneCharacterClass α ∈ D.classes := by
  rw [D.classes_eq_rankOne_of_determinant_embedding α hD]
  exact rankOneDeterminantData_mem n α hn

end FiniteGeneralLinear
