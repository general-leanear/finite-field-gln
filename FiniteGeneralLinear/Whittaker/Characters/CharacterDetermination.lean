module

public import FiniteGeneralLinear.Whittaker.Characters.Roots
public import FiniteGeneralLinear.Whittaker.Patterns.PatternCommutator
public import FiniteGeneralLinear.Whittaker.Characters.UnipotentRecursion
public import FiniteGeneralLinear.FiniteGroup.Fourier.CharacterPiExt

/-! # Upper-unipotent characters are determined by the simple roots

The last-column factorization reduces character comparison to the
elementary root subgroups. Non-simple root subgroups are commutators,
so the simple-root values suffice. These are the character identities
used when extending a highest-derivative vector to a
Zelevinsky vector.

## References

- Roditty2010, Chapter 6, §6.1, pp. 38–41; Math738Lectures, Chapter 6, §“Bessel functions,” and
  Chapter 7, Proposition 7.21.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F k : Type*} [Field F] [CommRing k] {n : ℕ}

theorem unipotentSection_rootElement (i j : Fin n) (hij : i < j) (t : F) :
    unipotentSection (rootElement i j hij t) =
      rootElement i.castSucc j.castSucc hij t := by
  apply Subtype.ext
  apply Units.ext
  ext a b
  change affineMatrix (Matrix.transvection i j t) 0 a b =
    (Matrix.transvection i.castSucc j.castSucc t) a b
  refine Fin.lastCases ?_ (fun a => ?_) a
  · simp [affineMatrix_last, Matrix.transvection, Matrix.one_apply]
  · refine Fin.lastCases ?_ (fun b => ?_) b
    · simp [Matrix.transvection, ]
    · simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply]

theorem unipotentRadical_single (i : Fin n) (t : F) :
    unipotentRadicalEmbedding (Multiplicative.ofAdd (Pi.single i t)) =
      rootElement i.castSucc (Fin.last n) i.isLt t := by
  apply Subtype.ext
  apply Units.ext
  ext a b
  change affineMatrix 1 (Pi.single i t) a b =
    (Matrix.transvection i.castSucc (Fin.last n) t) a b
  refine Fin.lastCases ?_ (fun a => ?_) a
  · simp [affineMatrix_last, Matrix.transvection, Matrix.one_apply]
  · refine Fin.lastCases ?_ (fun b => ?_) b
    · simp [Matrix.transvection, Matrix.single_apply, Pi.single_apply, eq_comm]
    · have hb : Fin.last n ≠ b.castSucc := by
        intro he
        have hh := congrArg Fin.val he
        change n = b.val at hh
        have hb := b.isLt
        omega
      simp [Matrix.transvection, Matrix.one_apply, hb]

theorem character_ext_roots : ∀ (n : ℕ)
    (χ η : Character k (upperUnipotent (F := F) n)),
    (∀ (i j : Fin n) (hij : i < j) (t : F), χ (rootElement i j hij t) =
      η (rootElement i j hij t)) → χ = η := by
  intro n
  induction n with
  | zero =>
    intro χ η _
    apply DFunLike.ext
    intro u
    have he : u = 1 := by
      apply Subtype.ext
      apply Units.ext
      ext i
      exact Fin.elim0 i
    rw [he, map_one, map_one]
  | succ n ih =>
    intro χ η h
    have hs : χ.comp unipotentSection = η.comp unipotentSection := ih _ _ (fun i j hij t => by
      change χ (unipotentSection (rootElement i j hij t)) =
        η (unipotentSection (rootElement i j hij t))
      simp only [unipotentSection_rootElement]
      exact h i.castSucc j.castSucc hij t)
    have hr : χ.comp unipotentRadicalEmbedding = η.comp unipotentRadicalEmbedding := by
      apply character_additive_pi_ext
      intro i t
      change χ (unipotentRadicalEmbedding (Multiplicative.ofAdd (Pi.single i t))) =
        η (unipotentRadicalEmbedding (Multiplicative.ofAdd (Pi.single i t)))
      simp only [unipotentRadical_single]
      exact h i.castSucc (Fin.last n) i.isLt t
    apply DFunLike.ext
    intro u
    have hu := congrArg χ (unipotent_factor u)
    have hv := congrArg η (unipotent_factor u)
    rw [map_mul] at hu hv
    exact hu.symm.trans ((congrArg₂ (· * ·)
      (DFunLike.congr_fun hr _) (DFunLike.congr_fun hs _)).trans hv)

theorem character_root_nonadjacent (χ : Character k (upperUnipotent (F := F) n))
    (i j : Fin n) (hij : i < j) (hne : i.val + 1 ≠ j.val) (t : F) :
    χ (rootElement i j hij t) = 1 := by
  have hij' : i.val + 1 < j.val := by change i.val < j.val at hij; omega
  let a : Fin n := ⟨i.val + 1, lt_trans hij' j.isLt⟩
  have hia : i < a := by change i.val < i.val + 1; omega
  have haj : a < j := hij'
  have he : rootElement i a hia t * rootElement a j haj 1 =
      rootElement a j haj 1 * rootElement i a hia t * rootElement i j hij t := by
    apply Subtype.ext
    apply Units.ext
    change Matrix.transvection i a t * Matrix.transvection a j 1 =
      Matrix.transvection a j 1 * Matrix.transvection i a t * Matrix.transvection i j t
    have hh := congrArg (fun g : GeneralLinear n F => g.val)
      (RootPattern.rootUnit_chain i a j (ne_of_lt hia) (ne_of_lt haj) (ne_of_lt hij) t 1)
    simpa only [RootPattern.rootUnit, Units.val_mul, mul_one] using hh
  have hc : χ (rootElement a j haj 1 * rootElement i a hia t) *
      χ (rootElement i j hij t) = χ (rootElement a j haj 1 * rootElement i a hia t) := by
    calc
      _ = χ (rootElement a j haj 1 * rootElement i a hia t * rootElement i j hij t) :=
        (map_mul χ _ _).symm
      _ = χ (rootElement i a hia t * rootElement a j haj 1) := congrArg χ he.symm
      _ = _ := by simp only [map_mul, mul_comm]
  exact mul_left_cancel (hc.trans (mul_one _).symm)

/-- The simple-root values determine the whole one-dimensional character. -/
theorem character_ext_simpleRoots (χ η : Character k (upperUnipotent (F := F) n))
    (h : ∀ (p : SimpleRoots n) (t : F),
      χ (rootElement p.val.1 p.val.2
        (by have := p.property; change p.val.1.val < p.val.2.val; omega) t) =
        η (rootElement p.val.1 p.val.2
          (by have := p.property; change p.val.1.val < p.val.2.val; omega) t)) :
    χ = η := by
  apply character_ext_roots
  intro i j hij t
  by_cases he : i.val + 1 = j.val
  · exact h ⟨(i, j), he⟩ t
  · rw [character_root_nonadjacent χ i j hij he t, character_root_nonadjacent η i j hij he t]

end FiniteGeneralLinear.Whittaker
