module

public import FiniteGeneralLinear.ParabolicInduction.InducingData.IrreduciblePairData
public import FiniteGeneralLinear.ParabolicInduction.InducingData.IrreducibleDataComparison
public import FiniteGeneralLinear.ParabolicInduction.CuspidalData.IteratedCuspidalInduction
public import FiniteGeneralLinear.ParabolicInduction.Blocks.GeneralLinearRepDegreeTransport

/-! # Adjoining a cuspidal power to an arbitrary first product

Flatten the successive inductions by Proposition 3.3 and compare their
ordered words. This proves the regrouping needed to use Lemma 5.3 in
the proof of Lemma 5.4, without requiring the first factor to be cuspidal.

## References

- Carmon2023, §5.1, branching tables (5.1)–(5.2), and Lemmas 5.2–5.4
(cuspidal Speh and Steinberg
  induction).
-/

@[expose] public section

noncomputable section

universe u

namespace FiniteGeneralLinear.IrreducibleInducingData

variable {F K : Type*} [Field F] [Field K] {m n : ℕ}

/-- Transport irreducible inducing data across an equality of total degrees. -/
def degreeEquiv (h : m = n) :
    IrreducibleInducingData F K m ≃ IrreducibleInducingData F K n := by
  subst n
  exact Equiv.refl _

theorem degreeEquiv_inducedRep_heq (h : m = n) (D : IrreducibleInducingData F K m) :
    HEq (degreeEquiv h D).inducedRep D.inducedRep := by
  subst n
  rfl

theorem degreeEquiv_word (h : m = n) (D : IrreducibleInducingData F K m) :
    (degreeEquiv h D).word = D.word := by
  subst n
  rfl

theorem degreeEquiv_trans {p : ℕ} (hmn : m = n) (hnp : n = p)
    (D : IrreducibleInducingData F K m) :
    degreeEquiv hnp (degreeEquiv hmn D) = degreeEquiv (hmn.trans hnp) D := by
  subst n
  subst p
  rfl

theorem degreeEquiv_character_congr (h : m = n)
    (D E : IrreducibleInducingData F K m)
    (he : D.inducedRep.ρ.character = E.inducedRep.ρ.character) :
    (degreeEquiv h D).inducedRep.ρ.character = (degreeEquiv h E).inducedRep.ρ.character := by
  subst n
  exact he

theorem degreeEquiv_inducedRep_character (h : m = n)
    (D : IrreducibleInducingData F K m) :
    (degreeEquiv h D).inducedRep.ρ.character =
      Representation.character (D.inducedRep.ρ.comp (generalLinearCongr h.symm).toMonoidHom) := by
  subst n
  rfl

theorem degreeEquiv_inducedRep_character_eq_transport (h : m = n)
    (D : IrreducibleInducingData F K m) :
    (degreeEquiv h D).inducedRep.ρ.character =
      (generalLinearRepDegreeEquiv h D.inducedRep).ρ.character := by
  subst n
  rfl

variable {k a : ℕ} (χ : IrreducibleCharacter K (GeneralLinear k F)) (hk : 0 < k)

/-- Repeated irreducible inducing factors, with the source's actual block coordinates. -/
def power (r : ℕ) : IrreducibleInducingData F K (r * k) where
  blocks :=
    { length := r
      size _ := k
      coordinates := Fintype.equivFinOfCardEq (by simp) }
  positive _ := hk
  characters _ := χ

@[simp] theorem power_word (r : ℕ) :
    (power χ hk r).word = List.replicate r (⟨k, χ⟩ : GeneralLinearIrreducible F K) := by
  simp [word, power]

variable (ha : 0 < a)

/-- The actual flattened datum after adjoining each successive terminal factor. -/
def successiveData (D : IrreducibleInducingData F K a) :
    (r : ℕ) → IrreducibleInducingData F K (iteratedInductionDegree a k r)
  | 0 => D
  | r + 1 => pair (iteratedInductionDegree_pos ha k r) hk
      (successiveData D r) (single hk χ)

theorem successiveData_word (D : IrreducibleInducingData F K a) (r : ℕ) :
    (successiveData χ hk ha D r).word =
      D.word ++ List.replicate r (⟨k, χ⟩ : GeneralLinearIrreducible F K) := by
  induction r with
  | zero =>
    change D.word = D.word ++ []
    exact (List.append_nil D.word).symm
  | succ r ih =>
    change (pair (iteratedInductionDegree_pos ha k r) hk
      (successiveData χ hk ha D r) (single hk χ)).word = _
    rw [pair_word (iteratedInductionDegree_pos ha k r) hk
      (successiveData χ hk ha D r) (single hk χ), ih, single_word, List.append_assoc]
    have hr := List.replicate_add r 1 (⟨k, χ⟩ : GeneralLinearIrreducible F K)
    simp only [List.replicate_one] at hr
    rw [← hr]

end FiniteGeneralLinear.IrreducibleInducingData

namespace FiniteGeneralLinear.IrreducibleInducingData

variable {F : Type u} [Field F] [Finite F] {a k : ℕ}
  (χ : IrreducibleCharacter ℂ (GeneralLinear k F)) (hk : 0 < k) (ha : 0 < a)

theorem successiveData_character (D : IrreducibleInducingData F ℂ a) (r : ℕ) :
    (iteratedCuspidalInduction.{u, 0} χ hk ha D.inducedRep r).ρ.character =
      (successiveData χ hk ha D r).inducedRep.ρ.character := by
  induction r with
  | zero => rfl
  | succ r ih =>
    let har := iteratedInductionDegree_pos ha k r
    let Dᵣ := successiveData χ hk ha D r
    let E := single hk χ
    let P := pairFactors har hk Dᵣ E
    have h₀ : (iteratedCuspidalInduction.{u, 0} χ hk ha D.inducedRep r).ρ.character =
        (P 0).inducedRep.ρ.character := ih
    have hχ : χ.representation.character = (P 1).inducedRep.ρ.character :=
      (IrreducibleCharacter.representation_character χ).trans (single_character hk χ).symm
    have hb := twoFactorInduction_character_congr har hk
      (iteratedCuspidalInduction.{u, 0} χ hk ha D.inducedRep r).ρ χ.representation
      (P 0).inducedRep.ρ (P 1).inducedRep.ρ h₀ hχ
    exact hb.trans (pairFamilyInduction_character har hk P)

/-- Successive induction agrees with the flattened induction by the whole power. -/
theorem iterated_character_eq_flat_power (D : IrreducibleInducingData F ℂ a)
    (r : ℕ) (hr : 0 < r) :
    Representation.character
      ((iteratedCuspidalInduction.{u, 0} χ hk ha D.inducedRep r).ρ.comp
        (generalLinearCongr (iteratedInductionDegree_eq a k r).symm).toMonoidHom) =
      (pair ha (Nat.mul_pos hr hk) D (power χ hk r)).inducedRep.ρ.character := by
  let Dᵣ := successiveData χ hk ha D r
  let h := iteratedInductionDegree_eq a k r
  let E := degreeEquiv h Dᵣ
  let Q := pair ha (Nat.mul_pos hr hk) D (power χ hk r)
  have hw : E.word = Q.word := by
    rw [degreeEquiv_word, successiveData_word, pair_word, power_word]
  have ht : Representation.character
      ((iteratedCuspidalInduction.{u, 0} χ hk ha D.inducedRep r).ρ.comp
        (generalLinearCongr h.symm).toMonoidHom) =
      Representation.character (Dᵣ.inducedRep.ρ.comp (generalLinearCongr h.symm).toMonoidHom) := by
    funext g
    exact congrFun (successiveData_character χ hk ha D r) (generalLinearCongr h.symm g)
  exact ht.trans ((degreeEquiv_inducedRep_character h Dᵣ).symm.trans
    (inducedRep_character_eq_of_word_eq E Q hw))

end FiniteGeneralLinear.IrreducibleInducingData
