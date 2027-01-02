module

public import FiniteGeneralLinear.Modular.Constituents.ModularProductConstituents
public import FiniteGeneralLinear.FiniteGroup.Representations.IrreducibleRepresentationClasses
public import FiniteGeneralLinear.FiniteGroup.TensorFamilies.TensorFamilySplit
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorIntertwiners
public import FiniteGeneralLinear.FiniteGroup.TensorFamilies.TensorFamilyIrreducible
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Irreducible constituents of a finite product

A finite-dimensional irreducible representation of a finite product is a
quotient of an external tensor family of irreducible factor representations.
The proof successively separates one factor and uses the two-factor quotient
construction; it requires neither semisimplicity nor a restriction on the
coefficient characteristic.
-/

@[expose] public section

noncomputable section
namespace FiniteGeneralLinear
open scoped TensorProduct
universe u v w z

variable (k : Type u) [Field k]

/-- The fixed-universe version, used for induction on the number of factors. -/
private theorem exists_family_irreducible_quotient_modular_same_universe
    {I : Type v} [Finite I] {G : I → Type w} [∀ i, Group (G i)]
    {V : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (ρ : Representation k (∀ i, G i) V) [Representation.IsIrreducible ρ] :
    ∃ cs : ∀ i, IrreducibleRepresentationClass k (G i),
      ∃ A : (externalTensorFamily (fun i => (cs i).representation)).IntertwiningMap ρ,
        Function.Surjective A := by
  classical
  let := Fintype.ofFinite I
  have main (n : ℕ) :
      ∀ (J : Type v) [Fintype J] (H : J → Type w) [∀ j, Group (H j)]
        (W : Type u) [AddCommGroup W] [Module k W] [Module.Finite k W]
        (σ : Representation k (∀ j, H j) W) [Representation.IsIrreducible σ],
        Fintype.card J = n →
        ∃ cs : ∀ j, IrreducibleRepresentationClass k (H j),
          ∃ A : (externalTensorFamily (fun j => (cs j).representation)).IntertwiningMap σ,
            Function.Surjective A := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro J _ H _ W _ _ _ σ _ hn
      by_cases hJ : Nonempty J
      · let j₀ : J := Classical.choice hJ
        let J₀ := ({j₀}ᶜ : Set J)
        let e := piTailHeadGroup (G := H) j₀
        let σ' : Representation k ((∀ j : J₀, H j) × H j₀) W :=
          σ.comp e.symm.toMonoidHom
        let : Representation.IsIrreducible σ' :=
          (irreducible_comp_groupEquiv_iff e.symm σ).mp inferInstance
        obtain ⟨S, T, hS, hT, A, hA⟩ := exists_product_irreducible_quotient_modular σ'
        let := hS
        let := hT
        have hlt : Fintype.card J₀ < n := by
          rw [← hn]
          exact Fintype.card_subtype_lt (x := j₀) (by simp [J₀])
        obtain ⟨cs, B, hB⟩ := ih (Fintype.card J₀) hlt J₀ (fun j => H j) _
          S.toRepresentation rfl
        let c := IrreducibleRepresentationClass.ofRepresentation T.toRepresentation
        obtain ⟨eT⟩ := (IrreducibleRepresentationClass.ofRepresentation_eq_iff
          T.toRepresentation c.representation).mp
            (IrreducibleRepresentationClass.ofRepresentation_representation c).symm
        let es := Equiv.piSplitAt j₀ (fun j => IrreducibleRepresentationClass k (H j))
        let ds : ∀ j, IrreducibleRepresentationClass k (H j) := es.symm (c, cs)
        have heq := es.apply_symm_apply (c, cs)
        have hhead : ds j₀ = c := congrArg Prod.fst heq
        have htail : (fun j : J₀ => ds j) = cs := congrArg Prod.snd heq
        have hBT : ∃ B' : (externalTensorFamily
            (fun j : J₀ => (ds j).representation)).IntertwiningMap S.toRepresentation,
            Function.Surjective B' := by
          have ex : ∃ B : (externalTensorFamily
              (fun j : J₀ => (cs j).representation)).IntertwiningMap S.toRepresentation,
              Function.Surjective B := ⟨B, hB⟩
          rw [← htail] at ex
          exact ex
        obtain ⟨B', hB'⟩ := hBT
        let E : (ds j₀).representation.Equiv T.toRepresentation := by
          rw [hhead]
          exact eT.symm
        let C := A.comp (externalTensorMap B' E.toIntertwiningMap)
        let ρsplit : Representation k (∀ j, H j) _ :=
          (externalTensor (externalTensorFamily (fun j : J₀ => (ds j).representation))
            (ds j₀).representation).comp e.toMonoidHom
        let D : ρsplit.IntertwiningMap σ :=
          ⟨C.toLinearMap, by
            intro g
            have h := C.isIntertwining' (e g)
            simpa [σ', ρsplit] using h⟩
        let split := externalTensorFamilySplitEquiv (fun j => (ds j).representation) j₀
        have hmap : Function.Surjective (externalTensorMap B' E.toIntertwiningMap) := by
          change Function.Surjective (TensorProduct.map B'.toLinearMap E.toLinearEquiv.toLinearMap)
          exact TensorProduct.map_surjective hB' E.toLinearEquiv.surjective
        have hC : Function.Surjective C := hA.comp hmap
        have hD : Function.Surjective D := hC
        exact ⟨ds, D.comp split.toIntertwiningMap, hD.comp split.toLinearEquiv.surjective⟩
      · let : IsEmpty J := not_nonempty_iff.mp hJ
        let : Nontrivial W := irreducible_nontrivial σ
        obtain ⟨v, hv⟩ := exists_ne (0 : W)
        let cs : ∀ j, IrreducibleRepresentationClass k (H j) := fun j => isEmptyElim j
        let e : (⨂[k] j, (cs j).representative) ≃ₗ[k] k := PiTensorProduct.isEmptyEquiv J
        let A : (externalTensorFamily (fun j => (cs j).representation)).IntertwiningMap σ :=
          ⟨(LinearMap.toSpanSingleton k W v).comp e.toLinearMap, by
            intro g
            have hg : g = 1 := Subsingleton.elim g 1
            rw [hg]
            ext x
            simp⟩
        have hA : A ≠ 0 := by
          intro h
          have hv' := congrArg (fun f : (externalTensorFamily
            (fun j => (cs j).representation)).IntertwiningMap σ => f (e.symm 1)) h
          have hvz : v = 0 := by simpa [A] using hv'
          exact hv hvz
        exact ⟨cs, A, (Representation.IsIrreducible.surjective_or_eq_zero A).resolve_right hA⟩
  exact main (Fintype.card I) I G V ρ rfl

/-- An irreducible representation of a finite product is a quotient of an
external tensor product of irreducible representations of its factors. -/
theorem exists_family_irreducible_quotient_modular
    {I : Type v} [Finite I] {G : I → Type w} [∀ i, Group (G i)]
    {V : Type z} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (ρ : Representation k (∀ i, G i) V) [Representation.IsIrreducible ρ] :
    ∃ cs : ∀ i, IrreducibleRepresentationClass k (G i),
      ∃ A : (externalTensorFamily (fun i => (cs i).representation)).IntertwiningMap ρ,
        Function.Surjective A := by
  let e := (Module.finBasis k V).equivFun
  let σ := transportRepresentation ρ e
  let E := transportRepresentationEquiv ρ e
  let : Representation.IsIrreducible σ := (irreducible_equiv_iff E).mp inferInstance
  obtain ⟨cs, A, hA⟩ := exists_family_irreducible_quotient_modular_same_universe k σ
  exact ⟨cs, E.symm.toIntertwiningMap.comp A, E.symm.surjective.comp hA⟩

/-- Over an algebraically closed field, the irreducible quotient is already
equivalent to the external tensor product of its irreducible factors. -/
theorem exists_family_irreducible_equiv_modular [IsAlgClosed k]
    {I : Type v} [Finite I] {G : I → Type w} [∀ i, Group (G i)]
    {V : Type z} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (ρ : Representation k (∀ i, G i) V) [Representation.IsIrreducible ρ] :
    ∃ cs : ∀ i, IrreducibleRepresentationClass k (G i),
      Nonempty ((externalTensorFamily (fun i => (cs i).representation)).Equiv ρ) := by
  obtain ⟨cs, A, hA⟩ := exists_family_irreducible_quotient_modular k ρ
  let : Representation.IsIrreducible (externalTensorFamily (fun i => (cs i).representation)) :=
    externalTensorFamily_irreducible _
  have hAn : A ≠ 0 := by
    let : Nontrivial V := irreducible_nontrivial ρ
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨x, hx⟩ := hA v
    intro h
    apply hv
    rw [← hx, h]
    simp
  exact ⟨cs, ⟨A.ofBijective ⟨
    (Representation.IsIrreducible.injective_or_eq_zero A).resolve_right hAn, hA⟩⟩⟩

end FiniteGeneralLinear
