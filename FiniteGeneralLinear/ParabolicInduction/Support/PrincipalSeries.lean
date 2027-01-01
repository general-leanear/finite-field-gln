module

public import FiniteGeneralLinear.ParabolicInduction.Support.DistinctSupport
public import FiniteGeneralLinear.ParabolicInduction.Support.RankOneCharacters
public import FiniteGeneralLinear.ParabolicInduction.Support.BlockSupportProduct

/-! # Principal series and rank-one cuspidal support

Principal series have only rank-one characters in their cuspidal support.
A full irreducible principal series has distinct inducing characters.

## References

- Math738Lectures, Chapter 5, §5.2.
- Carmon2023, Corollary 3.20 and Proposition 3.22.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F k : Type*} [Field F] [Finite F] [Field k] [CharZero k] [IsAlgClosed k]
  {n m : ℕ} {V W : Type*}
  [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Module.Finite k W]

/-- An irreducible principal series has only multiplicative characters in its support.

Reference: Math738Lectures, Chapter 5, §5.2, definition of principal-series representation
preceding the final principal-series corollary.
-/
def IsPrincipalSeries (π : Representation k (GeneralLinear n F) V)
    [Representation.IsIrreducible π] : Prop :=
  ∀ c ∈ cuspidalSupport π, ∃ α : Fˣ →* kˣ, c = rankOneCharacterClass α

/-- A full irreducible principal series has pairwise distinct character factors.

Reference: Math738Lectures, Chapter 5, §5.2, definition of full irreducible principal series;
Carmon2023, Corollary 3.20 (irreducibility for pairwise distinct
cuspidal factors).
-/
def IsFullIrreduciblePrincipalSeries (π : Representation k (GeneralLinear n F) V)
    [Representation.IsIrreducible π] : Prop :=
  IsPrincipalSeries π ∧ (cuspidalSupport π).Nodup

/-- The cuspidal support of a constituent of character induction is the inducing multiset.

Reference: Carmon2023, Theorem 3.18 (cuspidal multiplicity formula),
Proposition 3.22 and
Definition 3.23 (existence and definition of cuspidal support).
-/
theorem support_of_characterInduction (D : BlockDecomposition n) (hd : ∀ i, D.size i = 1)
    (α : Fin D.length → Fˣ →* kˣ)
    (π : Representation k (GeneralLinear n F) V) [Representation.IsIrreducible π]
    (hπ : IsSubrepresentation (W := CharacterInductionSpace D α) π (characterInduction D α)) :
    cuspidalSupport π = familyMultiset (fun i => rankOneCharacterClass (α i)) := by
  rw [D.cuspidalSupport_of_constituent _ π hπ, familyMultiset_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact cuspidalSupport_rankOne_twist (hd i) (α i)

/-- A constituent of induction from field characters satisfies the support definition.

Reference: Math738Lectures, Chapter 5, §5.2, definition of principal-series representation.
-/
theorem isPrincipalSeries_of_characterInduction
    (D : BlockDecomposition n) (hd : ∀ i, D.size i = 1)
    (α : Fin D.length → Fˣ →* kˣ)
    (π : Representation k (GeneralLinear n F) V) [Representation.IsIrreducible π]
    (hπ : IsSubrepresentation (W := CharacterInductionSpace D α)
      π (characterInduction D α)) : IsPrincipalSeries π := by
  intro c hc
  rw [support_of_characterInduction D hd α π hπ] at hc
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hc
  exact ⟨α i, rfl⟩

/-- Pairwise distinct inducing characters give a full irreducible principal series.

Reference: Carmon2023, Theorem 3.18, Proposition 3.22 and Definition
3.23; Math738Lectures,
Chapter 5, §5.2, definition of full irreducible principal series.
-/
theorem isFullPrincipalSeries_of_characterInduction
    (D : BlockDecomposition n) (hd : ∀ i, D.size i = 1)
    (α : Fin D.length → Fˣ →* kˣ) (hα : Function.Injective α)
    (π : Representation k (GeneralLinear n F) V) [Representation.IsIrreducible π]
    (hπ : IsSubrepresentation (W := CharacterInductionSpace D α) π (characterInduction D α)) :
    IsFullIrreduciblePrincipalSeries π := by
  refine ⟨isPrincipalSeries_of_characterInduction D hd α π hπ, ?_⟩
  rw [support_of_characterInduction D hd α π hπ]
  exact Finset.univ.nodup.map (rankOneCharacterClass_injective.comp hα)

/-- The support characterization gives an equivalence with a full induced representation
whose cuspidal factors are multiplicative characters of degree one.

Reference: Carmon2023, Corollary 3.20, Proposition 3.22 and
Definition 3.23; Math738Lectures,
Chapter 5, §5.2, definition of full irreducible principal series.
-/
theorem exists_inducing_equiv_of_fullPrincipalSeries
    (π : Representation k (GeneralLinear n F) V) [Representation.IsIrreducible π]
    (hπ : IsFullIrreduciblePrincipalSeries π) :
    ∃ D : CuspidalData F k n, Nonempty (π.Equiv D.induced) ∧ D.classes.Nodup ∧
      ∀ c ∈ D.classes, ∃ α : Fˣ →* kˣ, c = rankOneCharacterClass α := by
  obtain ⟨D, hD⟩ := exists_cuspidal_inducing_data π
  have he := cuspidalSupport_eq π D hD
  have hn : D.classes.Nodup := he ▸ hπ.2
  have := D.irreducible_of_nodup hn
  exact ⟨D, hD.nonempty_equiv, hn, he ▸ hπ.1⟩

end FiniteGeneralLinear
