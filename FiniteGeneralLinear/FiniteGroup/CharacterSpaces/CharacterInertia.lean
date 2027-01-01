module

public import FiniteGeneralLinear.FiniteGroup.Fourier.AbelianFourier
public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterConjugation
public import FiniteGeneralLinear.FiniteGroup.Jacquet.JacquetAdjunction
public import FiniteGeneralLinear.FiniteGroup.Induction.CoinductionReciprocity
public import FiniteGeneralLinear.FiniteGroup.Mackey.Mackey

/-!
# Induction from the inertia subgroup of a character

For a character of a finite normal subgroup, projecting translates of a vector
onto its eigenspace gives a surjection onto the representation induced from its
inertia subgroup. The proof uses orthogonal character projections and the
delta-function reconstruction of induction.

## References

- Related character stabilizers and induced decomposition:
Carmon2023, §2.1, Theorems 2.5–2.7;
  Math738Lectures, Chapter 2, “Harmonic analysis for finite groups.”
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  (N : Subgroup G) [N.Normal] (χ : Character ℂ N)

/-- The subgroup fixing a character of a normal subgroup under conjugation. -/
def characterInertia : Subgroup G where
  carrier := {g | ∀ h : N, χ (MulAut.conjNormal g h) = χ h}
  one_mem' h := by simp
  mul_mem' {g h} hg hh a := by rw [map_mul]; exact (hg _).trans (hh a)
  inv_mem' {g} hg a := by
    have h := hg (MulAut.conjNormal g⁻¹ a)
    simpa using h.symm

theorem characterInertia_preserves (g : characterInertia N χ) :
    PreservesCharacter N χ g.val := by
  intro h
  refine ⟨MulAut.conjNormal g.val⁻¹ h, ?_, (g⁻¹).property h⟩
  rw [MulAut.conjNormal_apply]
  group

/-- The inertia group acts on the chosen character eigenspace. -/
def inertiaRepresentation (ρ : Representation ℂ G V) :
    Representation ℂ (characterInertia N χ) (jacquet ρ N χ) :=
  jacquetRepresentation ρ N (characterInertia N χ) χ (characterInertia_preserves N χ)

variable [Fintype N]

/-- Averaging commutes with an element stabilizing the character. -/
theorem characterProjection_inertia (ρ : Representation ℂ G V)
    (g : characterInertia N χ) (v : V) :
    characterProjection (ρ.comp N.subtype) χ (ρ g.val v) =
      ρ g.val (characterProjection (ρ.comp N.subtype) χ v) := by
  simp only [characterProjection_apply, map_smul, map_sum]
  congr 1
  rw [← Equiv.sum_comp (MulAut.conjNormal g.val).toEquiv]
  apply Finset.sum_congr rfl
  intro h _
  change (χ (MulAut.conjNormal g.val h) : ℂ)⁻¹ •
    ρ (MulAut.conjNormal g.val h).val (ρ g.val v) =
      (χ h : ℂ)⁻¹ • ρ g.val (ρ h.val v)
  rw [g.property h, MulAut.conjNormal_apply]
  congr 1
  simp [← Module.End.mul_apply, ← map_mul, mul_assoc]

/-- The projection to the eigenspace, as a map of inertia-group representations. -/
def inertiaProjection (ρ : Representation ℂ G V) :
    Representation.IntertwiningMap (ρ.comp (characterInertia N χ).subtype)
      (inertiaRepresentation N χ ρ) where
  toLinearMap := (characterProjection (ρ.comp N.subtype) χ).codRestrict _ (fun v => by
    rw [jacquet_eq_characterSpace]
    exact characterProjection_mem _ _ v)
  isIntertwining' g := by
    ext v
    exact characterProjection_inertia N χ ρ g v

/-- The orbit map `v ↦ (g ↦ Pχ(ρ(g)v))`. -/
def inertiaOrbitMap (ρ : Representation ℂ G V) :
    ρ.IntertwiningMap (induced (characterInertia N χ) (inertiaRepresentation N χ ρ)) :=
  (coindHomEquiv (characterInertia N χ).subtype ρ (inertiaRepresentation N χ ρ)).symm
    (inertiaProjection N χ ρ)

@[simp] theorem inertiaOrbitMap_apply (ρ : Representation ℂ G V) (v : V) (g : G) :
    ((inertiaOrbitMap N χ ρ v).val g).val =
      characterProjection (ρ.comp N.subtype) χ (ρ g v) := rfl

/-- Away from the inertia group, a translated eigenvector has zero projection. -/
theorem characterProjection_translate_eq_zero (ρ : Representation ℂ G V)
    (g : G) (hg : g ∉ characterInertia N χ) (v : jacquet ρ N χ) :
    characterProjection (ρ.comp N.subtype) χ (ρ g v.val) = 0 := by
  let ω := χ.comp (MulAut.conjNormal g⁻¹).toMonoidHom
  have hω : χ ≠ ω := by
    intro h
    apply hg
    intro a
    have he := DFunLike.congr_fun h (MulAut.conjNormal g a)
    simpa [ω] using he
  apply characterProjection_orthogonal _ hω
  apply (mem_characterSpace _ _ _).mpr
  intro a
  change ρ a.val (ρ g v.val) = (χ (MulAut.conjNormal g⁻¹ a) : ℂ) • ρ g v.val
  have he : a.val * g = g * (MulAut.conjNormal g⁻¹ a).val := by
    rw [MulAut.conjNormal_apply]; group
  rw [← Module.End.mul_apply, ← ρ.map_mul, he, ρ.map_mul, Module.End.mul_apply,
    v.property, map_smul]

/-- The orbit map sends an eigenvector to its inducing delta function. -/
theorem inertiaOrbitMap_eigenvector (ρ : Representation ℂ G V) (v : jacquet ρ N χ) :
    inertiaOrbitMap N χ ρ v.val = inductionDelta (inertiaRepresentation N χ ρ) v := by
  classical
  apply Subtype.ext
  funext g
  apply Subtype.ext
  by_cases hg : g ∈ characterInertia N χ
  · change characterProjection (ρ.comp N.subtype) χ (ρ g v.val) = _
    rw [characterProjection_inertia N χ ρ ⟨g, hg⟩]
    have hv : v.val ∈ characterSpace (ρ.comp N.subtype) χ := by
      rw [← jacquet_eq_characterSpace]; exact v.property
    rw [characterProjection_of_mem _ _ hv]
    exact congrArg Subtype.val (inductionDelta_apply_mem
      (inertiaRepresentation N χ ρ) v ⟨g, hg⟩).symm
  · rw [inductionDelta_apply_not_mem _ _ _ hg]
    exact characterProjection_translate_eq_zero N χ ρ g hg v

/-- Projection of translates surjects onto induction from the inertia group. -/
theorem inertiaOrbitMap_surjective [Finite G] (ρ : Representation ℂ G V) :
    Function.Surjective (inertiaOrbitMap N χ ρ) := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite (characterInertia N χ)
  intro f
  refine ⟨(Fintype.card (characterInertia N χ) : ℂ)⁻¹ •
    ∑ g : G, ρ g⁻¹ (f.val g).val, ?_⟩
  rw [map_smul, map_sum]
  simp_rw [(inertiaOrbitMap N χ ρ).isIntertwining, inertiaOrbitMap_eigenvector]
  rw [induction_reconstruction, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

end FiniteGeneralLinear

namespace FiniteGeneralLinear

open scoped IsMulCommutative

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  (N : Subgroup G) [N.Normal] [Fintype N] (χ : Character ℂ N)

/-- Conjugation transports the character projector. -/
theorem characterProjection_conjugate (ρ : Representation ℂ G V) (g : G) (v : V) :
    characterProjection (ρ.comp N.subtype) χ (ρ g v) =
      ρ g (characterProjection (ρ.comp N.subtype)
        (χ.comp (MulAut.conjNormal g).toMonoidHom) v) := by
  simp only [characterProjection_apply, map_smul, map_sum]
  congr 1
  rw [← Equiv.sum_comp (MulAut.conjNormal g).toEquiv]
  apply Finset.sum_congr rfl
  intro h _
  change (χ (MulAut.conjNormal g h) : ℂ)⁻¹ •
    ρ (MulAut.conjNormal g h).val (ρ g v) =
      (χ (MulAut.conjNormal g h) : ℂ)⁻¹ • ρ g (ρ h.val v)
  rw [MulAut.conjNormal_apply]
  congr 1
  simp [← Module.End.mul_apply, ← map_mul, mul_assoc]

/-- If the nontrivial characters form one orbit, the orbit map kills exactly
the radical-fixed vectors.
-/
theorem inertiaOrbitMap_ker [IsMulCommutative N]
    (hχ : χ ≠ 1)
    (horbit : ∀ ω : Character ℂ N, ω ≠ 1 →
      ∃ g : G, ω = χ.comp (MulAut.conjNormal g).toMonoidHom)
    (ρ : Representation ℂ G V) :
    LinearMap.ker (inertiaOrbitMap N χ ρ).toLinearMap =
      Representation.invariants (ρ.comp N.subtype) := by
  classical
  let := Fintype.ofFinite (Character ℂ N)
  apply le_antisymm
  · intro v hv
    have hz (ω : Character ℂ N) (hω : ω ≠ 1) :
        characterProjection (ρ.comp N.subtype) ω v = 0 := by
      obtain ⟨g, rfl⟩ := horbit ω hω
      have he := congrArg (fun f : InducedSpace (characterInertia N χ)
          (inertiaRepresentation N χ ρ) => (f.val g).val) (LinearMap.mem_ker.mp hv)
      change characterProjection (ρ.comp N.subtype) χ (ρ g v) = 0 at he
      rw [characterProjection_conjugate] at he
      have hh := congrArg (ρ g⁻¹) he
      rw [map_zero, ← Module.End.mul_apply, ← ρ.map_mul, inv_mul_cancel, ρ.map_one] at hh
      exact hh
    have he := sum_characterProjection_multiplicative (ρ.comp N.subtype) v
    rw [Finset.sum_eq_single (1 : Character ℂ N)] at he
    · rw [← he]
      have hm := characterProjection_mem (ρ.comp N.subtype) (1 : Character ℂ N) v
      simpa [characterSpace] using hm
    · intro ω _ hω
      exact hz ω hω
    · simp
  · intro v hv
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    funext g
    apply Subtype.ext
    change characterProjection (ρ.comp N.subtype) χ (ρ g v) = 0
    apply characterProjection_orthogonal _ hχ
    have hm := Representation.le_comap_invariants ρ N g hv
    simpa [characterSpace] using hm

/-- The orbit map together with the invariant projection. -/
def inertiaSplittingMap (ρ : Representation ℂ G V) :
    ρ.IntertwiningMap ((induced (characterInertia N χ) (inertiaRepresentation N χ ρ)).prod
      (Representation.toInvariants ρ N)) where
  toLinearMap := (inertiaOrbitMap N χ ρ).toLinearMap.prod (averagingToInvariants ρ N)
  isIntertwining' g := by
    apply LinearMap.ext
    intro v
    apply Prod.ext
    · change inertiaOrbitMap N χ ρ (ρ g v) = _
      rw [(inertiaOrbitMap N χ ρ).isIntertwining]
      rfl
    · apply Subtype.ext
      exact averagingProjection_normal ρ N g v

/-- The fundamental splitting for a normal abelian subgroup with a single
nontrivial character orbit. -/
def inertiaSplittingEquiv [Finite G] [IsMulCommutative N]
    (hχ : χ ≠ 1)
    (horbit : ∀ ω : Character ℂ N, ω ≠ 1 →
      ∃ g : G, ω = χ.comp (MulAut.conjNormal g).toMonoidHom)
    (ρ : Representation ℂ G V) :
    ρ.Equiv ((induced (characterInertia N χ) (inertiaRepresentation N χ ρ)).prod
      (Representation.toInvariants ρ N)) := by
  let A := inertiaOrbitMap N χ ρ
  let P := averagingToInvariants ρ N
  have hker := inertiaOrbitMap_ker N χ hχ horbit ρ
  have hA : Function.Surjective A := inertiaOrbitMap_surjective N χ ρ
  have hi : Function.Injective (inertiaSplittingMap N χ ρ) := by
    intro v w he
    have hzero : inertiaSplittingMap N χ ρ (v - w) = 0 := by rw [map_sub, he, sub_self]
    have ha : A (v - w) = 0 := congrArg Prod.fst hzero
    have hp : P (v - w) = 0 := congrArg Prod.snd hzero
    have hm : v - w ∈ Representation.invariants (ρ.comp N.subtype) := by
      rw [← hker]; exact ha
    have hx := averagingProjection_of_invariant (ρ.comp N.subtype) hm
    have hz := congrArg Subtype.val hp
    change averagingProjection (ρ.comp N.subtype) (v - w) = 0 at hz
    rw [hx] at hz
    exact sub_eq_zero.mp hz
  have hs : Function.Surjective (inertiaSplittingMap N χ ρ) := by
    rintro ⟨f, w⟩
    obtain ⟨v, hv⟩ := hA f
    let z := w - P v
    have hz : A z.val = 0 := by
      apply LinearMap.mem_ker.mp
      rw [hker]
      exact z.property
    refine ⟨v + z.val, Prod.ext ?_ ?_⟩
    · change A (v + z.val) = f
      rw [map_add, hz, add_zero, hv]
    · change P (v + z.val) = w
      rw [map_add]
      have hp : P z.val = z := averagingToInvariants_subtype ρ N z
      rw [hp]
      dsimp [z]
      abel
  exact Representation.Equiv.mk
    (LinearEquiv.ofBijective (inertiaSplittingMap N χ ρ).toLinearMap ⟨hi, hs⟩)
    (inertiaSplittingMap N χ ρ).isIntertwining'

end FiniteGeneralLinear
