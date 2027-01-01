module

public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorIntertwiners
public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterSpaces

/-!
# Equivalences of external tensor products

Equivalences of factor representations induce an equivalence of their
external tensor products without a semisimplicity assumption.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G H V V' W W' : Type*} [CommRing k] [Group G] [Group H]
  [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
  [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']

/-- Equivalences on two factors give an equivalence of their external
tensor products. -/
def externalTensorEquiv {ρ : Representation k G V} {ρ' : Representation k G V'}
    {τ : Representation k H W} {τ' : Representation k H W'}
    (e : ρ.Equiv ρ') (f : τ.Equiv τ') :
    (externalTensor ρ τ).Equiv (externalTensor ρ' τ') :=
  Representation.Equiv.mk (TensorProduct.congr e.toLinearEquiv f.toLinearEquiv)
    (externalTensorMap e.toIntertwiningMap f.toIntertwiningMap).isIntertwining'

/-- Tensoring a character in the first factor is the corresponding twist of
the second factor. -/
def externalTensorCharacterLeftEquiv {K G' H' Z : Type*} [Field K] [Group G'] [Group H']
    [AddCommGroup Z] [Module K Z] (χ : Character K G') (ρ : Representation K H' Z) :
    (externalTensor (characterRepresentation χ) ρ).Equiv
      (characterTwist (ρ.comp (MonoidHom.snd G' H')) (χ.comp (MonoidHom.fst G' H'))) :=
  Representation.Equiv.mk (TensorProduct.lid K Z) (by
    rintro ⟨h, j⟩
    apply TensorProduct.ext
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    simp [externalTensor, Representation.tprod, characterRepresentation_apply,
      characterTwist_apply, smul_smul, mul_comm])

/-- Equivalences in every factor give an equivalence of external tensor
families, including an empty or infinite index set. -/
def externalTensorFamilyEquiv {I : Type*} {L P Q : I → Type*}
    [∀ i, Group (L i)] [∀ i, AddCommGroup (P i)] [∀ i, Module k (P i)]
    [∀ i, AddCommGroup (Q i)] [∀ i, Module k (Q i)]
    {ρ : ∀ i, Representation k (L i) (P i)} {σ : ∀ i, Representation k (L i) (Q i)}
    (e : ∀ i, (ρ i).Equiv (σ i)) :
    (externalTensorFamily ρ).Equiv (externalTensorFamily σ) := by
  refine Representation.Equiv.mk (PiTensorProduct.congr (fun i => (e i).toLinearEquiv)) ?_
  intro g
  change (PiTensorProduct.map (fun i => (e i).toLinearEquiv.toLinearMap)).comp
      (PiTensorProduct.map (fun i => ρ i (g i))) =
    (PiTensorProduct.map (fun i => σ i (g i))).comp
      (PiTensorProduct.map (fun i => (e i).toLinearEquiv.toLinearMap))
  rw [← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
  congr 1
  funext i
  exact (e i).isIntertwining' (g i)

end FiniteGeneralLinear
