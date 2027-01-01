module

public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.Averaging
public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterTwist
public import FiniteGeneralLinear.FiniteGroup.Constituents.Multiplicity
public import FiniteGeneralLinear.FiniteGroup.Representations.ScalarRepresentations
public import Mathlib.LinearAlgebra.Projection

/-!
# Character eigenspaces and twisted averaging

The projection onto a character eigenspace identifies twisted coinvariants
with eigenvectors. Evaluation at `1` identifies maps from the character with
eigenvectors, while restriction identifies maps to it with their linear dual.

## References

- Carmon2023, §2.1, Definition 2.1 (Jacquet module as a
character-isotypic component);
  Math738Lectures, Chapter 2, “Harmonic analysis for finite groups.”
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The scalar representation associated to a multiplicative character. -/
def characterRepresentation (χ : Character k G) : Representation k G k :=
  characterTwist (Representation.trivial k G k) χ

@[simp]
theorem characterRepresentation_apply (χ : Character k G) (g : G) (a : k) :
    characterRepresentation χ g a = (χ g : k) * a := rfl

@[simp]
theorem characterRepresentation_character (χ : Character k G) (g : G) :
    (characterRepresentation χ).character g = (χ g : k) := by
  rw [characterRepresentation, characterTwist_character]
  simp [Representation.character, Representation.trivial]

/-- The subspace on which the whole group acts by `χ`. -/
def characterSpace (ρ : Representation k G V) (χ : Character k G) : Submodule k V :=
  Representation.invariants (characterTwist ρ χ⁻¹)

@[simp]
theorem mem_characterSpace (ρ : Representation k G V) (χ : Character k G) (v : V) :
    v ∈ characterSpace ρ χ ↔ ∀ g, ρ g v = (χ g : k) • v := by
  simp only [characterSpace, Representation.mem_invariants, characterTwist_apply,
    MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
  constructor
  · intro hv g
    have h := congrArg (fun w => (χ g : k) • w) (hv g)
    simpa only [smul_smul, mul_inv_cancel₀ (χ g).ne_zero, one_smul] using h
  · intro hv g
    rw [hv g, smul_smul, inv_mul_cancel₀ (χ g).ne_zero, one_smul]

theorem jacquet_eq_characterSpace (ρ : Representation k G V) (H : Subgroup G)
    (χ : Character k H) : jacquet ρ H χ = characterSpace (ρ.comp H.subtype) χ := by
  ext v
  simp only [mem_jacquet, mem_characterSpace, MonoidHom.comp_apply, Subgroup.subtype_apply]

/-- Evaluation at `1` identifies character embeddings with eigenvectors. -/
def characterSpaceHomEquiv (ρ : Representation k G V) (χ : Character k G) :
    (characterRepresentation χ).IntertwiningMap ρ ≃ₗ[k] characterSpace ρ χ where
  toFun A := ⟨A 1, (mem_characterSpace ρ χ _).mpr (fun g => by
    rw [← A.isIntertwining]
    change A ((χ g : k) * 1) = (χ g : k) • A 1
    simpa using A.toLinearMap.map_smul (χ g : k) (1 : k))⟩
  invFun v := {
    toLinearMap := LinearMap.toSpanSingleton k V v.val
    isIntertwining' g := by
      apply LinearMap.ext
      intro a
      change ((χ g : k) * a) • v.val = ρ g (a • v.val)
      rw [map_smul, (mem_characterSpace ρ χ v.val).mp v.property g,
        smul_smul, mul_comm] }
  left_inv A := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    change a • A 1 = A a
    simpa using (A.toLinearMap.map_smul a (1 : k)).symm
  right_inv v := by apply Subtype.ext; exact one_smul k v.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- An equivariant map restricts to character eigenspaces. -/
def characterSpaceMap {ρ : Representation k G V} {σ : Representation k G W}
    (A : ρ.IntertwiningMap σ) (χ : Character k G) :
    characterSpace ρ χ →ₗ[k] characterSpace σ χ :=
  A.toLinearMap.restrict (fun v hv => (mem_characterSpace σ χ _).mpr (fun g => by
    change σ g (A v) = (χ g : k) • A v
    rw [← A.isIntertwining, (mem_characterSpace ρ χ v).mp hv g, map_smul]))

section Averaging

variable [Fintype G] [CharZero k]

/-- The normalized character-weighted projection. -/
def characterProjection (ρ : Representation k G V) (χ : Character k G) : V →ₗ[k] V :=
  averagingProjection (characterTwist ρ χ⁻¹)

omit [CharZero k] in
theorem characterProjection_apply (ρ : Representation k G V) (χ : Character k G) (v : V) :
    characterProjection ρ χ v = (Fintype.card G : k)⁻¹ •
      ∑ g, (χ g : k)⁻¹ • ρ g v := by
  simp [characterProjection, averagingProjection, sumAction_apply]

omit [CharZero k] in
/-- Character-weighted averaging has image in the character eigenspace. -/
theorem characterProjection_mem (ρ : Representation k G V) (χ : Character k G) (v : V) :
    characterProjection ρ χ v ∈ characterSpace ρ χ :=
  averagingProjection_mem _ v

theorem characterProjection_of_mem (ρ : Representation k G V) (χ : Character k G)
    {v : V} (hv : v ∈ characterSpace ρ χ) : characterProjection ρ χ v = v :=
  averagingProjection_of_invariant _ hv

theorem characterProjection_isProj (ρ : Representation k G V) (χ : Character k G) :
    LinearMap.IsProj (characterSpace ρ χ) (characterProjection ρ χ) :=
  ⟨characterProjection_mem ρ χ, fun _ => characterProjection_of_mem ρ χ⟩

/-- Character averaging with its natural codomain. -/
def projectCharacterSpace (ρ : Representation k G V) (χ : Character k G) :
    V →ₗ[k] characterSpace ρ χ := (characterProjection_isProj ρ χ).codRestrict

@[simp]
theorem projectCharacterSpace_of_mem (ρ : Representation k G V) (χ : Character k G)
    (v : characterSpace ρ χ) : projectCharacterSpace ρ χ v = v :=
  (characterProjection_isProj ρ χ).codRestrict_apply_cod v

omit [CharZero k] in
/-- The projection transforms by the prescribed character on the right too. -/
theorem characterProjection_action (ρ : Representation k G V) (χ : Character k G)
    (g : G) (v : V) : characterProjection ρ χ (ρ g v) =
      (χ g : k) • characterProjection ρ χ v := by
  have he : ∀ x : G, (χ x : k)⁻¹ • ρ x (ρ g v) =
      (χ g : k) • ((χ (x * g) : k)⁻¹ • ρ (x * g) v) := by
    intro x
    simp only [map_mul, Units.val_mul, Module.End.mul_apply, mul_inv_rev, smul_smul]
    rw [← mul_assoc, mul_inv_cancel₀ (χ g).ne_zero, one_mul]
  rw [characterProjection_apply, characterProjection_apply]
  simp_rw [he]
  rw [← Finset.smul_sum,
    Function.Bijective.sum_comp (Group.mulRight_bijective g)
      (fun x : G => (χ x : k)⁻¹ • ρ x v)]
  exact smul_comm _ _ _

theorem projectCharacterSpace_action (ρ : Representation k G V) (χ : Character k G)
    (g : G) (v : V) : projectCharacterSpace ρ χ (ρ g v) =
      (χ g : k) • projectCharacterSpace ρ χ v :=
  Subtype.ext (characterProjection_action ρ χ g v)

/-- Whittaker functionals are exactly linear forms on the character eigenspace. -/
def characterFunctionalEquiv (ρ : Representation k G V) (χ : Character k G) :
    ρ.IntertwiningMap (characterRepresentation χ) ≃ₗ[k]
      Module.Dual k (characterSpace ρ χ) where
  toFun A := A.toLinearMap.comp (characterSpace ρ χ).subtype
  invFun f := {
    toLinearMap := f.comp (projectCharacterSpace ρ χ)
    isIntertwining' g := by
      ext v
      change f (projectCharacterSpace ρ χ (ρ g v)) = (χ g : k) * f _
      rw [projectCharacterSpace_action, map_smul, smul_eq_mul] }
  left_inv A := by
    apply Representation.IntertwiningMap.ext
    ext v
    change A (characterProjection ρ χ v) = A v
    rw [characterProjection_apply, map_smul, map_sum]
    have he (g : G) : A ((χ g : k)⁻¹ • ρ g v) = A v := by
      rw [map_smul, A.isIntertwining, characterRepresentation_apply, smul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ (χ g).ne_zero, one_mul]
    simp only [he, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
  right_inv f := by ext v; exact congrArg f (projectCharacterSpace_of_mem ρ χ v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The relation space defining twisted coinvariants. -/
def characterRelations (ρ : Representation k G V) (χ : Character k G) : Submodule k V :=
  Submodule.span k {w | ∃ g v, w = ρ g v - (χ g : k) • v}

/-- The kernel of character averaging is exactly the coinvariant relation space. -/
theorem characterProjection_ker (ρ : Representation k G V) (χ : Character k G) :
    LinearMap.ker (characterProjection ρ χ) = characterRelations ρ χ := by
  apply le_antisymm
  · intro v hv
    have hc : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsum : (Fintype.card G : k)⁻¹ •
        ∑ g, (χ g : k)⁻¹ • (ρ g v - (χ g : k) • v) ∈ characterRelations ρ χ := by
      apply Submodule.smul_mem
      apply Submodule.sum_mem
      intro g _
      apply Submodule.smul_mem
      exact Submodule.subset_span ⟨g, v, rfl⟩
    have he : (Fintype.card G : k)⁻¹ •
        ∑ g, (χ g : k)⁻¹ • (ρ g v - (χ g : k) • v) = -v := by
      simp only [smul_sub, smul_smul, inv_mul_cancel₀ (χ _).ne_zero, one_smul,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, smul_sub]
      rw [← characterProjection_apply, LinearMap.mem_ker.mp hv,
        ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hc, one_smul, zero_sub]
    exact (characterRelations ρ χ).neg_mem_iff.mp (he ▸ hsum)
  · apply Submodule.span_le.mpr
    rintro w ⟨g, v, rfl⟩
    simp [LinearMap.mem_ker, characterProjection_action]

omit [Fintype G] in
/-- Eigenvectors split off from the twisted coinvariant relations. -/
theorem characterRelations_isCompl [Finite G] (ρ : Representation k G V) (χ : Character k G) :
    IsCompl (characterSpace ρ χ) (characterRelations ρ χ) := by
  let := Fintype.ofFinite G
  rw [← characterProjection_ker]
  exact (characterProjection_isProj ρ χ).isCompl

/-- Split the representation space into its character eigenspace and the twisted coinvariant
relations. -/
def characterSpaceDecomposition (ρ : Representation k G V) (χ : Character k G) :
    V ≃ₗ[k] characterSpace ρ χ × characterRelations ρ χ :=
  ((characterSpace ρ χ).prodEquivOfIsCompl _ (characterRelations_isCompl ρ χ)).symm

/-- Twisted coinvariants and character eigenvectors are isomorphic. -/
def characterCoinvariantsEquiv (ρ : Representation k G V) (χ : Character k G) :
    (V ⧸ characterRelations ρ χ) ≃ₗ[k] characterSpace ρ χ :=
  (characterRelations ρ χ).quotientEquivOfIsCompl _ (characterRelations_isCompl ρ χ).symm

omit [CharZero k] in
theorem characterProjection_natural {ρ : Representation k G V} {σ : Representation k G W}
    (A : ρ.IntertwiningMap σ) (χ : Character k G) (v : V) :
    A (characterProjection ρ χ v) = characterProjection σ χ (A v) := by
  simp only [characterProjection_apply, map_smul, map_sum, A.isIntertwining]

omit [Fintype G] [CharZero k] in
/-- Character eigenspaces preserve injections. -/
theorem characterSpaceMap_injective {ρ : Representation k G V} {σ : Representation k G W}
    (A : ρ.IntertwiningMap σ) (χ : Character k G) (hA : Function.Injective A) :
    Function.Injective (characterSpaceMap A χ) := by
  intro v w h
  apply Subtype.ext
  exact hA (congrArg Subtype.val h)

omit [Fintype G] in
/-- Averaging lifts character eigenvectors through any equivariant surjection. -/
theorem characterSpaceMap_surjective [Finite G]
    {ρ : Representation k G V} {σ : Representation k G W}
    (A : ρ.IntertwiningMap σ) (χ : Character k G) (hA : Function.Surjective A) :
    Function.Surjective (characterSpaceMap A χ) := by
  let := Fintype.ofFinite G
  intro w
  obtain ⟨v, hv⟩ := hA w.val
  refine ⟨projectCharacterSpace ρ χ v, Subtype.ext ?_⟩
  change A (characterProjection ρ χ v) = w.val
  rw [characterProjection_natural, hv, characterProjection_of_mem σ χ w.property]

omit [Fintype G] in
/-- Character eigenspaces preserve exact sequences. -/
theorem characterSpaceMap_exact [Finite G] {U : Type*} [AddCommGroup U] [Module k U]
    {ρ : Representation k G V} {σ : Representation k G W} {τ : Representation k G U}
    (A : ρ.IntertwiningMap σ) (B : σ.IntertwiningMap τ) (χ : Character k G)
    (h : LinearMap.range A.toLinearMap = LinearMap.ker B.toLinearMap) :
    LinearMap.range (characterSpaceMap A χ) = LinearMap.ker (characterSpaceMap B χ) := by
  let := Fintype.ofFinite G
  apply le_antisymm
  · rintro w ⟨v, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change B (A v.val) = 0
    apply LinearMap.mem_ker.mp
    rw [← h]
    exact LinearMap.mem_range_self A.toLinearMap v.val
  · intro w hw
    have hw' : w.val ∈ LinearMap.ker B.toLinearMap := by
      exact congrArg Subtype.val (LinearMap.mem_ker.mp hw)
    rw [← h] at hw'
    obtain ⟨v, hv⟩ := hw'
    change A v = w.val at hv
    refine ⟨projectCharacterSpace ρ χ v, Subtype.ext ?_⟩
    change A (characterProjection ρ χ v) = w.val
    rw [characterProjection_natural, hv, characterProjection_of_mem σ χ w.property]

omit [Fintype G] in
theorem finrank_characterFunctionals [Finite G]
    (ρ : Representation k G V) (χ : Character k G) :
    Module.finrank k (ρ.IntertwiningMap (characterRepresentation χ)) =
      Module.finrank k (characterSpace ρ χ) := by
  let := Fintype.ofFinite G
  rw [(characterFunctionalEquiv ρ χ).finrank_eq, Subspace.dual_finrank_eq]

end Averaging

end FiniteGeneralLinear
