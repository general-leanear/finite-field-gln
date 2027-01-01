module

public import FiniteGeneralLinear.ParabolicInduction.Blocks.TwoBlockUnipotent
public import FiniteGeneralLinear.Whittaker.Patterns.PatternGeneration
public import FiniteGeneralLinear.ParabolicInduction.Blocks.TwoBlockDiagonal

/-! # Elementary-root tests for two-block Jacquet vectors

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.BlockDecomposition

variable {F : Type*} [Field F] {a b n : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n)

/-- The root pattern consisting of entries from the first coordinate block to the second. -/
def twoUpperPattern : RootPattern n where
  rel x y := ∃ i j, x = e (.inl i) ∧ y = e (.inr j)
  trans := by
    rintro x y z ⟨i, j, hx, hy⟩ ⟨l, m, hy', hz⟩
    exact (Sum.inr_ne_inl (e.injective (hy.symm.trans hy'))).elim
  irrefl x := by
    rintro ⟨i, j, hx, hy⟩
    exact Sum.inl_ne_inr (e.injective (hx.symm.trans hy))

variable [Finite F]

theorem upperBlockAt_mem_pattern (X : Matrix (Fin a) (Fin b) F) :
    upperBlockAt e X ∈ (twoUpperPattern e).subgroup := by
  classical
  apply (RootPattern.mem_subgroup _ _).mpr
  intro x y hxy
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  rw [upperBlockAt_entry]
  simp only [e.injective.eq_iff]
  cases x with
  | inl x => cases y with
    | inl y => simp [Matrix.one_apply]
    | inr y => exact (hxy ⟨x, y, rfl, rfl⟩).elim
  | inr x => cases y <;> simp [Matrix.one_apply]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem upperBlockAt_fixed_of_roots (π : Representation ℂ (GeneralLinear n F) V) (v : V)
    (hv : ∀ (i : Fin a) (j : Fin b) (t : F),
      π (RootPattern.rootUnit (e (.inl i)) (e (.inr j))
        (fun he => Sum.inl_ne_inr (e.injective he)) t) v = v)
    (X : Matrix (Fin a) (Fin b) F) : π (upperBlockAt e X) v = v := by
  have hm : v ∈ FiniteGeneralLinear.jacquet π (twoUpperPattern e).subgroup 1 := by
    apply (twoUpperPattern e).mem_jacquet_of_roots
    rintro x y ⟨i, j, rfl, rfl⟩ t
    simpa only [MonoidHom.one_apply, Units.val_one, one_smul] using hv i j t
  simpa only [MonoidHom.one_apply, Units.val_one, one_smul] using
    hm ⟨upperBlockAt e X, upperBlockAt_mem_pattern e X⟩

/-- The first Levi factor as an ambient group homomorphism. -/
def twoFirstEmbedding : GeneralLinear a F →* GeneralLinear n F :=
  (two e).parabolic.subtype.comp
    ((twoSection e).comp (MonoidHom.inl (GeneralLinear a F) (GeneralLinear b F)))

omit [Finite F] in
@[simp] theorem twoFirstEmbedding_entry (g : GeneralLinear a F) (x y : Fin a ⊕ Fin b) :
    (twoFirstEmbedding e g).val (e x) (e y) =
      Matrix.fromBlocks g.val 0 0 1 x y := twoSection_entry e (g, 1) x y

end FiniteGeneralLinear.BlockDecomposition
