module

public import FiniteGeneralLinear.FiniteGroup.Representations.Basic

/-!
# Jacquet modules (§2.1)

The thesis's Jacquet module is a character eigenspace (not a quotient).

## References

- Carmon2023, Theorem 3.15 (parabolic Mackey formula), and §3.17
(proper Jacquet spaces and
  cuspidality).
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {k G V : Type*} [CommRing k] [Group G]
  [AddCommGroup V] [Module k V]

/-- Definition 2.1: the `χ`-Jacquet module of `ρ` along `H`. -/
def jacquet (ρ : Representation k G V) (H : Subgroup G) (χ : Character k H) :
    Submodule k V where
  carrier := {v | ∀ h : H, ρ h v = (χ h : k) • v}
  zero_mem' := by simp
  add_mem' := by intro v w hv hw h; simp [map_add, hv h, hw h, smul_add]
  smul_mem' := by
    intro a v hv h
    simp [map_smul, hv h, smul_comm a (χ h : k)]

@[simp]
theorem mem_jacquet (ρ : Representation k G V) (H : Subgroup G)
    (χ : Character k H) (v : V) :
    v ∈ jacquet ρ H χ ↔ ∀ h : H, ρ h v = (χ h : k) • v := Iff.rfl

/-- The untwisted Jacquet module is the space of `H`-fixed vectors. -/
theorem jacquet_trivial (ρ : Representation k G V) (H : Subgroup G) :
    jacquet ρ H 1 = Representation.invariants (ρ.comp H.subtype) := by
  ext v
  simp [Representation.mem_invariants]

/-- Fixed spaces are unchanged when a subgroup is replaced by its image. -/
theorem jacquet_trivial_map {K : Type*} [Group K] (φ : K →* G) (H : Subgroup K)
    (ρ : Representation k G V) :
    jacquet (ρ.comp φ) H 1 = jacquet ρ (H.map φ) 1 := by
  ext v
  simp only [mem_jacquet, MonoidHom.one_apply, Units.val_one, one_smul]
  constructor
  · intro hv g
    obtain ⟨h, hh, he⟩ := g.property
    rw [← he]
    exact hv ⟨h, hh⟩
  · intro hv h
    exact hv ⟨φ h, ⟨h.val, h.property, rfl⟩⟩

/-- Definition 2.2, expressed without choosing a conjugation map on the subgroup.
The equation `h * g = g * h'` says that `h' = g⁻¹ * h * g`. -/
def PreservesCharacter (H : Subgroup G) (χ : Character k H) (g : G) : Prop :=
  ∀ h : H, ∃ h' : H, (h : G) * g = g * h' ∧ χ h' = χ h

theorem preservesCharacter_one (H : Subgroup G) (χ : Character k H) :
    PreservesCharacter H χ 1 := by
  intro h
  exact ⟨h, by simp, rfl⟩

theorem PreservesCharacter.mul {H : Subgroup G} {χ : Character k H} {g₁ g₂ : G}
    (h₁ : PreservesCharacter H χ g₁) (h₂ : PreservesCharacter H χ g₂) :
    PreservesCharacter H χ (g₁ * g₂) := by
  intro h
  obtain ⟨h', hh', hc'⟩ := h₁ h
  obtain ⟨h'', hh'', hc''⟩ := h₂ h'
  refine ⟨h'', ?_, hc''.trans hc'⟩
  calc
    (h : G) * (g₁ * g₂) = ((h : G) * g₁) * g₂ := (mul_assoc ..).symm
    _ = (g₁ * h') * g₂ := by rw [hh']
    _ = g₁ * ((h' : G) * g₂) := mul_assoc ..
    _ = g₁ * (g₂ * h'') := by rw [hh'']
    _ = (g₁ * g₂) * h'' := (mul_assoc ..).symm

/-- Conjugation preserves the subgroup and its character. -/
theorem PreservesCharacter.conjugate {H : Subgroup G} {χ : Character k H} {g : G}
    (hg : PreservesCharacter H χ g) (h : H) :
    ∃ h' : H, g⁻¹ * h * g = h' ∧ χ h' = χ h := by
  obtain ⟨h', he, hc⟩ := hg h
  refine ⟨h', ?_, hc⟩
  simpa [mul_assoc] using congrArg (fun a => g⁻¹ * a) he

/-- The action asserted after Definition 2.2 preserves the Jacquet space. -/
theorem jacquet_stable (ρ : Representation k G V) {H : Subgroup G}
    {χ : Character k H} {g : G} (hg : PreservesCharacter H χ g)
    {v : V} (hv : v ∈ jacquet ρ H χ) : ρ g v ∈ jacquet ρ H χ := by
  intro h
  obtain ⟨h', hh', hc⟩ := hg h
  calc
    ρ h (ρ g v) = ρ ((h : G) * g) v := by simp
    _ = ρ (g * h') v := by rw [hh']
    _ = ρ g (ρ h' v) := by simp
    _ = (χ h : k) • ρ g v := by rw [hv h', hc, map_smul]

/-- The representation of a character-preserving subgroup on the Jacquet module. -/
def jacquetRepresentation (ρ : Representation k G V) (H K : Subgroup G)
    (χ : Character k H) (hK : ∀ g : K, PreservesCharacter H χ g) :
    Representation k K (jacquet ρ H χ) where
  toFun g := (ρ g).restrict (fun _ hv => jacquet_stable ρ (hK g) hv)
  map_one' := by ext v; simp
  map_mul' g h := by ext v; simp

end FiniteGeneralLinear
