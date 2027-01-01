module

public import FiniteGeneralLinear.ParabolicInduction.Products.ParabolicAdjunction
public import FiniteGeneralLinear.FiniteGroup.TensorFamilies.TensorFamilyIrreducibles
public import FiniteGeneralLinear.FiniteGroup.Constituents.SubrepresentationFunctors
public import FiniteGeneralLinear.ParabolicInduction.Blocks.GeneralLinearCongr

/-!
# Cuspidality under equivalence and irreducible parabolic inducing data

## References

- Carmon2023, Propositions 3.2–3.4 (parabolic-induction construction
and basic identities), and
  Theorems 3.15 and 3.18 (Mackey multiplicity formula); Math738Lectures, Chapter 4, section on
  parabolic induction.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F k V W : Type*} [Field F] [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {n : ℕ}

/-- Cuspidality is preserved by representation equivalence. -/
theorem IsCuspidal.of_equiv {ρ : Representation k (GeneralLinear n F) V}
    {σ : Representation k (GeneralLinear n F) W} (hρ : IsCuspidal ρ) (e : ρ.Equiv σ) :
    IsCuspidal σ := by
  rw [isCuspidal_iff_no_fixed_vectors] at hρ ⊢
  intro μ hμ w hw
  have hz := hρ μ hμ (e.symm w) (fun u => by
    have he := congrArg (fun f : W →ₗ[k] V => f w) (e.symm.isIntertwining' u.val)
    exact he.symm.trans (congrArg e.symm (hw u)))
  have := congrArg e hz
  simpa using this

/-- Transport along equality of degrees preserves cuspidality. -/
theorem IsCuspidal.degree_transport {m n : ℕ} (h : m = n)
    (ρ : Representation k (GeneralLinear n F) V) (hρ : IsCuspidal ρ) :
    IsCuspidal (ρ.comp (generalLinearCongr h).toMonoidHom) := by
  subst n
  exact hρ

variable [Finite F] [CharZero k] [IsAlgClosed k] [Module.Finite k V]

/-- Every noncuspidal irreducible embeds in a proper induction of irreducible block factors. -/
theorem exists_proper_irreducible_parabolic_inducing_data
    (ρ : Representation k (GeneralLinear n F) V) [Representation.IsIrreducible ρ]
    (hρ : ¬ IsCuspidal ρ) :
    ∃ μ : Composition n, 1 < μ.length ∧
      ∃ χ : ∀ i, IrreducibleCharacter k (GeneralLinear (μ.blocksFun i) F),
        IsSubrepresentation ρ (parabolicProduct μ (fun i => (χ i).representation)) := by
  obtain ⟨μ, hμ, hu⟩ := exists_injective_parabolicJacquetUnit_of_not_cuspidal ρ hρ
  have hJ : ParabolicJacquetSpace μ ρ ≠ ⊥ := by
    intro h
    have hz : parabolicJacquetUnit μ ρ = 0 := (parabolicJacquetUnit_eq_zero_iff μ ρ).mpr
      (by rwa [← parabolicJacquetSpace_eq])
    let := irreducible_nontrivial ρ
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (hu (by rw [hz]; simp))
  let : Nontrivial (ParabolicJacquetSpace μ ρ) := Submodule.nontrivial_iff_ne_bot.mpr hJ
  let : NeZero (Nat.card (LeviGroup (F := F) μ) : k) :=
    ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨S, hS⟩ := exists_irreducible_subrepresentation (parabolicJacquet μ ρ)
  let := hS
  obtain ⟨χ, hχ⟩ := irreducible_finPi_character
    (fun i => GeneralLinear (μ.blocksFun i) F) S.toRepresentation
  let σ := externalTensorFamily (fun i => (χ i).representation)
  have hchar : S.toRepresentation.character = σ.character := by
    funext g
    rw [hχ, externalTensorFamily_character]
    simp only [IrreducibleCharacter.representation_character]
  obtain ⟨e⟩ := (representation_equiv_iff_character_eq S.toRepresentation σ).mpr hchar
  have hpos : 0 < Module.finrank k (S.toRepresentation.IntertwiningMap (parabolicJacquet μ ρ)) :=
    (Module.finrank_pos_iff_exists_ne_zero (R := k)).mpr
      ⟨subrepresentationInclusion S, subrepresentationInclusion_ne_zero _ S⟩
  rw [finrank_intertwining_comm] at hpos
  obtain ⟨A, hA⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k)
    (M := Representation.IntertwiningMap (parabolicJacquet μ ρ) S.toRepresentation)).mp hpos
  let B := e.toIntertwiningMap.comp A
  have hB : B ≠ 0 := by
    intro h
    apply hA
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    change A v = 0
    apply e.injective
    have hz := congrArg (fun f : Representation.IntertwiningMap (parabolicJacquet μ ρ) σ => f v) h
    change e (A v) = 0 at hz
    change e (A v) = e 0
    rw [map_zero]
    exact hz
  let C : Representation.IntertwiningMap ρ (parabolicInduction μ σ) :=
    (parabolicAdjunction μ ρ σ).symm B
  have hC : C ≠ 0 := by
    intro h
    exact hB ((LinearEquiv.map_eq_zero_iff (parabolicAdjunction μ ρ σ).symm).mp h)
  exact ⟨μ, hμ, χ, C, (Representation.IsIrreducible.injective_or_eq_zero
    (V := V) (W := InducedSpace (parabolic μ) (σ.comp (leviProjection μ)))
    (ρ := ρ) C).resolve_right hC⟩

end FiniteGeneralLinear
