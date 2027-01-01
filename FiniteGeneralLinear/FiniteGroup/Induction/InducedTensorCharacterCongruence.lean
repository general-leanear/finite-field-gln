module

public import FiniteGeneralLinear.FiniteGroup.TensorFamilies.TensorFamilyCharacters
public import FiniteGeneralLinear.FiniteGroup.Characters.CharacterEquivalence
public import FiniteGeneralLinear.FiniteGroup.Induction.InductionProperties

/-! # Character congruence for induction of tensor families

## References

- Related tensor induction and character decomposition: Carmon2023,
§3.1, Propositions 3.2–3.4;
  Theorem 3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {K G I : Type*} [Field K] [CharZero K] [Group G] [Finite I]
  {L V W : I → Type*} [∀ i, Group (L i)] [∀ i, Finite (L i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)] [∀ i, Module.Finite K (W i)]

/-- Inducing external tensor families with equal factor characters gives equal induced
characters. -/
theorem inducedTensorFamily_character_congr (H : Subgroup G) (p : H →* ∀ i, L i)
    (π : ∀ i, Representation K (L i) (V i)) (τ : ∀ i, Representation K (L i) (W i))
    (he : ∀ i, (π i).character = (τ i).character) :
    (induced H ((externalTensorFamily π).comp p)).character =
      (induced H ((externalTensorFamily τ).comp p)).character := by
  let := Fintype.ofFinite I
  have hc : (externalTensorFamily π).character = (externalTensorFamily τ).character := by
    funext g
    rw [externalTensorFamily_character, externalTensorFamily_character]
    apply Finset.prod_congr rfl
    intro i _
    exact congrFun (he i) (g i)
  let e := Classical.choice ((representation_equiv_iff_character_eq _ _).mpr hc)
  exact Representation.char_iso (coindEquiv H.subtype (representationCompEquiv p e))

end FiniteGeneralLinear
