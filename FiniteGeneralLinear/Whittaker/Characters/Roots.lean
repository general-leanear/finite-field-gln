module

public import FiniteGeneralLinear.Whittaker.Models.Scaling
public import FiniteGeneralLinear.Whittaker.Characters.Permutations
public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.GelfandTrick

/-! # Root subgroups and the support equations for bi-Whittaker functions

## References

- Carmon2023, §4.1, root subgroups and pattern subgroups;
Math738Lectures, Lemma 6.3.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F : Type*} [Field F] {n : ℕ}

/-- An elementary upper unipotent matrix. -/
def rootElement (i j : Fin n) (hij : i < j) (x : F) : upperUnipotent (F := F) n :=
  ⟨⟨Matrix.transvection i j x, Matrix.transvection i j (-x),
    by rw [Matrix.transvection_mul_transvection_same i j (ne_of_lt hij)]; simp,
    by rw [Matrix.transvection_mul_transvection_same i j (ne_of_lt hij)]; simp⟩,
    (mem_upperUnipotent_iff _).mpr ⟨
      fun a b hab => Bruhat.transvection_blockTriangular id i j x (Or.inl hij.le) hab,
      fun a => by
        change (Matrix.transvection i j x) a a = 1
        simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_eq]
        rw [Matrix.single_apply_of_ne]
        · simp
        · rintro ⟨rfl, rfl⟩; exact (lt_irrefl _ hij)⟩⟩

@[simp]
theorem rootElement_val (i j : Fin n) (hij : i < j) (x : F) :
    (rootElement i j hij x).val.val = Matrix.transvection i j x := rfl

theorem simpleRootSum_rootElement (i j : Fin n) (hij : i < j) (x : F) :
    simpleRootSum (rootElement i j hij x).val.val = if i.val + 1 = j.val then x else 0 := by
  classical
  have he (p : SimpleRoots n) :
      (rootElement i j hij x).val.val p.val.1 p.val.2 =
        if (p.val.1, p.val.2) = (i, j) then x else 0 := by
    have hp : p.val.1 ≠ p.val.2 := by
      intro h
      have := congrArg Fin.val h
      have := p.property
      omega
    have he : (i = p.val.1 ∧ j = p.val.2) ↔ p.val = (i, j) := by
      constructor
      · rintro ⟨h1, h2⟩; exact Prod.ext h1.symm h2.symm
      · intro h; exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
    simp [Matrix.transvection, Matrix.single_apply, hp, he]
  unfold simpleRootSum
  simp_rw [he]
  split_ifs with hadj
  · let p : SimpleRoots n := ⟨(i, j), hadj⟩
    have hh (a : SimpleRoots n) : (a.val.1, a.val.2) = (i, j) ↔ a = p :=
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp [hh]
  · apply Finset.sum_eq_zero
    intro p _
    have hp : (p.val.1, p.val.2) ≠ (i, j) := by
      intro h
      have h1 : p.val.1.val = i.val := congrArg (fun a : Fin n × Fin n => a.1.val) h
      have h2 : p.val.2.val = j.val := congrArg (fun a : Fin n × Fin n => a.2.val) h
      exact hadj (by have := p.property; omega)
    simp [hp]

/-- A nontrivial additive character separates scalar multiples of its argument. -/
theorem addChar_scalar_injective (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) {a b : F}
    (h : ∀ x : F, ψ (a * x) = ψ (b * x)) : a = b := by
  by_contra hab
  obtain ⟨t, ht⟩ := AddChar.ne_one_iff.mp hψ
  have hdiff (x : F) : ψ ((a - b) * x) = 1 := by
    rw [sub_mul, AddChar.map_sub_eq_div, h, div_self (ψ.val_isUnit _).ne_zero]
  have hn : a - b ≠ 0 := sub_ne_zero.mpr hab
  have he := hdiff (t / (a - b))
  rw [mul_div_cancel₀ _ hn] at he
  exact ht he

/-- A column-weighted permutation matrix. -/
def monomial (w : Equiv.Perm (Fin n)) (d : Fin n → Fˣ) : GeneralLinear n F :=
  permutationMatrix w * diagonalUnit d

theorem monomial_entry (w : Equiv.Perm (Fin n)) (d : Fin n → Fˣ) (i j : Fin n) :
    (monomial w d).val i j = if i = w j then (d j : F) else 0 := by
  change ((permutationMatrix w).val * Matrix.diagonal (fun j => (d j : F)) :
    Matrix (Fin n) (Fin n) F) i j = _
  rw [Matrix.mul_diagonal, permutationMatrix_apply]
  split_ifs <;> simp

/-- Conjugation carries a root subgroup to the permuted root, with its diagonal weight. -/
theorem rootElement_monomial (w : Equiv.Perm (Fin n)) (d : Fin n → Fˣ)
    (i j : Fin n) (hij : i < j) (hwij : w i < w j) (x : F) :
    (rootElement (w i) (w j) hwij ((d i : F) * (d j : F)⁻¹ * x)).val * monomial w d =
      monomial w d * (rootElement i j hij x).val := by
  apply Units.ext
  change (1 + Matrix.single (w i) (w j) ((d i : F) * (d j : F)⁻¹ * x)) *
      (monomial w d).val = (monomial w d).val * (1 + Matrix.single i j x)
  rw [add_mul, mul_add, one_mul, mul_one]
  congr 1
  ext a b
  by_cases ha : a = w i <;> by_cases hb : b = j
  · subst a; subst b
    simp only [Matrix.single_mul_apply_same, Matrix.mul_single_apply_same, monomial_entry, ite_true]
    field_simp
  · subst a
    rw [Matrix.single_mul_apply_same, Matrix.mul_single_apply_of_ne _ _ _ _ _ hb]
    simp [monomial_entry, w.injective.eq_iff, Ne.symm hb]
  · subst b
    rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ ha, Matrix.mul_single_apply_same]
    simp [monomial_entry, ha]
  · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ ha, Matrix.mul_single_apply_of_ne _ _ _ _ _ hb]

/-- The root stabilizers force every ascent of a supported permutation to be
consecutive, and force equal weights along that ascent.
-/
theorem supported_monomial_ascents (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (f : GeneralLinear n F → ℂ) (hf : IsBiCharacter (character ψ) f)
    (w : Equiv.Perm (Fin n)) (d : Fin n → Fˣ) (hfd : f (monomial w d) ≠ 0)
    (i j : Fin n) (hij : i.val + 1 = j.val) (hwij : w i < w j) :
    (w i).val + 1 = (w j).val ∧ d i = d j := by
  have hij' : i < j := by change i.val < j.val; omega
  have he (x : F) :
      ψ (if (w i).val + 1 = (w j).val then (d i : F) * (d j : F)⁻¹ * x else 0) = ψ x := by
    have h := congrArg (fun a : ℂˣ => (a : ℂ)) (hf.stabilizer hfd
      (rootElement (w i) (w j) hwij ((d i : F) * (d j : F)⁻¹ * x))
      (rootElement i j hij' x) (rootElement_monomial w d i j hij' hwij x))
    simpa only [character_val, simpleRootSum_rootElement, hij, ite_true] using h
  have hadj : (w i).val + 1 = (w j).val := by
    by_contra hn
    obtain ⟨x, hx⟩ := AddChar.ne_one_iff.mp hψ
    exact hx (by simpa only [hn, ite_false, AddChar.map_zero_eq_one] using (he x).symm)
  refine ⟨hadj, ?_⟩
  have hd : (d i : F) * (d j : F)⁻¹ = 1 :=
    addChar_scalar_injective ψ hψ (fun x => by simpa only [hadj, ite_true, one_mul] using he x)
  apply Units.ext
  exact (mul_inv_eq_one₀ (d j).ne_zero).mp hd

end FiniteGeneralLinear.Whittaker
