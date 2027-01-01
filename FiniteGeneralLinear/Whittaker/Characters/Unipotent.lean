module

public import FiniteGeneralLinear.ParabolicInduction.Bruhat.BorelBruhat
public import FiniteGeneralLinear.FiniteGroup.Fourier.AdditiveCharacters
public import FiniteGeneralLinear.FiniteGroup.Representations.Basic

/-!
# The standard nondegenerate character of the upper unipotent subgroup

## References

- Carmon2023, §§4.1–4.2 (root subgroups and Whittaker vectors);
Roditty2010, §2.4, pp. 9–12;
  Math738Lectures, Chapter 6, “Whittaker models.”
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F : Type*} [Field F] {n : ℕ}

/-- Entrywise description of the maximal upper unipotent subgroup. -/
theorem mem_upperUnipotent_iff (g : GeneralLinear n F) :
    g ∈ upperUnipotent n ↔
      (∀ i j : Fin n, j < i → g.val i j = 0) ∧ ∀ i, g.val i i = 1 := by
  rw [mem_unipotentRadical]
  constructor
  · rintro ⟨hg, hdiag⟩
    refine ⟨fun i j hij => hg (by simpa only [Fin.lt_def, ones_index_val] using hij), ?_⟩
    intro i
    let μ := Composition.ones n
    have he := congrArg (fun d => (d (μ.index i)).val (μ.invEmbedding i) (μ.invEmbedding i)) hdiag
    change g.val (μ.embedding (μ.index i) (μ.invEmbedding i))
      (μ.embedding (μ.index i) (μ.invEmbedding i)) = _ at he
    simpa only [Composition.embedding_comp_inv, Pi.one_apply, Units.val_one,
      Matrix.one_apply_eq] using he
  · rintro ⟨htri, hdiag⟩
    have hg : g ∈ parabolic (Composition.ones n) := by
      intro i j hij
      exact htri i j (by simpa only [Fin.lt_def, ones_index_val] using hij)
    refine ⟨hg, ?_⟩
    funext i
    apply Units.ext
    ext a b
    have hab : a = b := by
      apply Fin.ext
      have ha := a.isLt
      have hb := b.isLt
      have hs : (Composition.ones n).blocksFun i = 1 := Composition.ones_blocksFun n i
      have ha' : a.val < 1 := ha.trans_le hs.le
      have hb' : b.val < 1 := hb.trans_le hs.le
      omega
    subst b
    change g.val ((Composition.ones n).embedding i a) ((Composition.ones n).embedding i a) = _
    simpa using hdiag ((Composition.ones n).embedding i a)

theorem upperUnipotent_below (u : upperUnipotent (F := F) n) (i j : Fin n) (h : j < i) :
    u.val.val i j = 0 := (mem_upperUnipotent_iff u.val).mp u.property |>.1 i j h

@[simp]
theorem upperUnipotent_diag (u : upperUnipotent (F := F) n) (i : Fin n) :
    u.val.val i i = 1 := (mem_upperUnipotent_iff u.val).mp u.property |>.2 i

/-- Entries on the first superdiagonal add under multiplication. -/
theorem upperUnipotent_mul_adjacent (u v : upperUnipotent (F := F) n)
    (i j : Fin n) (hij : i.val + 1 = j.val) :
    (u * v).val.val i j = u.val.val i j + v.val.val i j := by
  have hne : i ≠ j := by intro h; have := congrArg Fin.val h; omega
  change (∑ a : Fin n, u.val.val i a * v.val.val a j) = _
  have hz : ∀ a ∈ (Finset.univ : Finset (Fin n)), a ∉ ({i, j} : Finset (Fin n)) →
      u.val.val i a * v.val.val a j = 0 := by
    intro a _ ha
    have hai : a ≠ i := fun h => ha (by simp [h])
    have haj : a ≠ j := fun h => ha (by simp [h])
    by_cases ha : a < i
    · rw [upperUnipotent_below u i a ha, zero_mul]
    · have hja : j < a := by
        have hia : i.val ≠ a.val := fun h => hai (Fin.ext h).symm
        have hja : j.val ≠ a.val := fun h => haj (Fin.ext h).symm
        simp only [Fin.lt_def] at ha ⊢
        omega
      rw [upperUnipotent_below v a j hja, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin n))) hz]
  simp [hne, add_comm]

/-- Positions on the first superdiagonal. -/
abbrev SimpleRoots (n : ℕ) := {p : Fin n × Fin n // p.1.val + 1 = p.2.val}

/-- Sum of the entries on the first superdiagonal. -/
def simpleRootSum (A : Matrix (Fin n) (Fin n) F) : F :=
  ∑ p : SimpleRoots n, A p.val.1 p.val.2

theorem simpleRootSum_mul (u v : upperUnipotent (F := F) n) :
    simpleRootSum (u * v).val.val = simpleRootSum u.val.val + simpleRootSum v.val.val := by
  unfold simpleRootSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  exact upperUnipotent_mul_adjacent u v p.val.1 p.val.2 p.property

@[simp]
theorem simpleRootSum_one : simpleRootSum (1 : Matrix (Fin n) (Fin n) F) = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  have hp : p.val.1 ≠ p.val.2 := by
    intro h
    have he := congrArg Fin.val h
    have := p.property
    omega
  simp [hp]

/-- The additive superdiagonal sum as a group homomorphism. -/
def simpleRootSumHom : upperUnipotent (F := F) n →* Multiplicative F where
  toFun u := Multiplicative.ofAdd (simpleRootSum u.val.val)
  map_one' := by
    change simpleRootSum (1 : Matrix (Fin n) (Fin n) F) = 0
    exact simpleRootSum_one
  map_mul' u v := by
    change simpleRootSum (u * v).val.val = simpleRootSum u.val.val + simpleRootSum v.val.val
    exact simpleRootSum_mul u v

/-- The standard Whittaker character `u ↦ ψ(∑ uᵢ,ᵢ₊₁)`. -/
def character (ψ : AddChar F ℂ) : Character ℂ (upperUnipotent (F := F) n) :=
  (ψ.toMonoidHom.comp simpleRootSumHom).toHomUnits

@[simp]
theorem character_val (ψ : AddChar F ℂ) (u : upperUnipotent (F := F) n) :
    (character ψ u : ℂ) = ψ (simpleRootSum u.val.val) := rfl

end FiniteGeneralLinear.Whittaker
