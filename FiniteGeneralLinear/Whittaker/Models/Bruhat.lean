module

public import FiniteGeneralLinear.Whittaker.Characters.Roots
public import FiniteGeneralLinear.Whittaker.Characters.Involution

/-! # Unipotent Bruhat decomposition and reflection of supported monomials

## References

- Carmon2023, §3.12, Theorem 3.12 (Bruhat decomposition); related
Whittaker support:
  Math738Lectures, Lemma 6.3.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F : Type*} [Field F] {n : ℕ}

/-- Separate the diagonal from an upper triangular unit. -/
theorem borel_factor (b : GeneralLinear n F) (hb : b ∈ borel n) :
    ∃ (u : upperUnipotent n) (d : Fin n → Fˣ), b = u.val * diagonalUnit d := by
  have ht : b.val.IsUpperTriangular := fun i j h =>
    hb (by simpa only [Fin.lt_def, ones_index_val, id_eq] using h)
  have hn (i : Fin n) : b.val i i ≠ 0 := ht.det_ne_zero_iff.mp b.det_ne_zero i
  let d : Fin n → Fˣ := fun i => Units.mk0 (b.val i i) (hn i)
  let u : upperUnipotent (F := F) n := ⟨b * (diagonalUnit d)⁻¹, by
    apply (mem_upperUnipotent_iff _).mpr
    constructor
    · intro i j h
      change (b.val * Matrix.diagonal (fun j => (((d j)⁻¹ : Fˣ) : F))) i j = 0
      rw [Matrix.mul_diagonal, ht h, zero_mul]
    · intro i
      change (b.val * Matrix.diagonal (fun j => (((d j)⁻¹ : Fˣ) : F))) i i = 1
      rw [Matrix.mul_diagonal]
      exact mul_inv_cancel₀ (hn i)⟩
  exact ⟨u, d, by dsimp [u]; group⟩

/-- Multiplying a permutation matrix by diagonal matrices gives its row and column scalars in
monomial form. -/
theorem diagonal_monomial (w : Equiv.Perm (Fin n)) (d e : Fin n → Fˣ) :
    diagonalUnit d * permutationMatrix w * diagonalUnit e =
      monomial w (fun i => d (w i) * e i) := by
  apply Units.ext
  ext i j
  change ((Matrix.diagonal (fun i => (d i : F)) * (permutationMatrix w).val) *
    Matrix.diagonal (fun i => (e i : F)) : Matrix (Fin n) (Fin n) F) i j = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, permutationMatrix_apply, monomial_entry]
  split_ifs with hij
  · subst i; simp
  · simp

/-- Every matrix lies in a double coset of a weighted permutation matrix for `Uₙ`. -/
theorem exists_unipotent_monomial (g : GeneralLinear n F) :
    ∃ (u v : upperUnipotent n) (w : Equiv.Perm (Fin n)) (d : Fin n → Fˣ),
      g = u.val * monomial w d * v.val := by
  obtain ⟨w, hw⟩ := Bruhat.exists_parabolic_permutation (Composition.ones n) (Composition.ones n) g
  obtain ⟨a, ha, b, hb, he⟩ := DoubleCoset.mem_doubleCoset.mp hw
  obtain ⟨u, d, hd⟩ := borel_factor a ha
  obtain ⟨v, e, he'⟩ := borel_factor b hb
  let v' := diagonalConjugation e v
  refine ⟨u, v', w, (fun i => d (w i) * e i), ?_⟩
  rw [he, hd, he', ← diagonal_monomial]
  change u.val * diagonalUnit d * permutationMatrix w * (v.val * diagonalUnit e) =
    u.val * (diagonalUnit d * permutationMatrix w * diagonalUnit e) *
      ((diagonalUnit e)⁻¹ * v.val * diagonalUnit e)
  group

/-- Every supported monomial is fixed by reflection in the anti-diagonal. -/
theorem supported_monomial_reflection (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (f : GeneralLinear n F → ℂ) (hf : IsBiCharacter (character ψ) f)
    (w : Equiv.Perm (Fin n)) (d : Fin n → Fˣ) (hfd : f (monomial w d) ≠ 0) :
    reflection (monomial w d) = monomial w d := by
  have ha := supported_monomial_ascents ψ hψ f hf w d hfd
  have hr := consecutiveAscents_reflection w (fun i j hij hwij => (ha i j hij hwij).1)
    d (fun i j hij hwij => (ha i j hij hwij).2)
  apply Units.ext
  ext i j
  rw [reflection_entry, monomial_entry, monomial_entry]
  by_cases hij : i = w j
  · subst i
    rw [(hr j).1, ite_eq_left rfl, ite_eq_left rfl, (hr j).2]
  · have hji : j.rev ≠ w i.rev := by
      intro h
      have ht := (hr i.rev).1
      rw [← h, Fin.rev_rev, Fin.rev_rev] at ht
      exact hij ht.symm
    simp [hij, hji]

/-- Reflection preserves the standard character on `Uₙ`. -/
theorem character_reflection (ψ : AddChar F ℂ) (u : upperUnipotent (F := F) n) :
    character ψ ⟨reflection u.val, reflection_mem_upperUnipotent u⟩ = character ψ u := by
  apply Units.ext
  simp only [character_val, simpleRootSum_reflection]

/-- The anti-involution fixes every bi-Whittaker function. -/
theorem biCharacter_reflection (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (f : GeneralLinear n F → ℂ) (hf : IsBiCharacter (character ψ) f)
    (g : GeneralLinear n F) : f (reflection g) = f g := by
  have hn (g : GeneralLinear n F) (hg : f g ≠ 0) : f (reflection g) = f g := by
    obtain ⟨u, v, w, d, rfl⟩ := exists_unipotent_monomial g
    have hm : f (monomial w d) ≠ 0 := by
      intro hz
      exact hg (by rw [hf u v, hz, mul_zero])
    have hr := supported_monomial_reflection ψ hψ f hf w d hm
    let u' : upperUnipotent n := ⟨reflection u.val, reflection_mem_upperUnipotent u⟩
    let v' : upperUnipotent n := ⟨reflection v.val, reflection_mem_upperUnipotent v⟩
    rw [reflection_mul, reflection_mul, hr]
    change f (v'.val * (monomial w d * u'.val)) = f (u.val * monomial w d * v.val)
    rw [← mul_assoc, hf v' u', hf u v]
    have hu : character ψ u' = character ψ u := character_reflection ψ u
    have hv : character ψ v' = character ψ v := character_reflection ψ v
    rw [hu, hv, mul_comm (character ψ v : ℂ)]
  by_cases hg : f g = 0
  · by_cases ht : f (reflection g) = 0
    · rw [ht, hg]
    · have he := hn (reflection g) ht
      simpa only [reflection_twice] using he.symm
  · exact hn g hg

end FiniteGeneralLinear.Whittaker
