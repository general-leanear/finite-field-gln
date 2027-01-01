module

public import FiniteGeneralLinear.FiniteGroup.Mackey.MackeyDecomposition

/-!
# Mackey decomposition with prescribed representatives

The concrete Bruhat representatives need not agree with a quotient's arbitrary
chosen representatives. This version evaluates kernels on any prescribed
complete set of representatives, keeping the resulting intertwining spaces
attached to those actual group elements.

## References

- Carmon2023, §2.1, Theorems 2.6–2.7 (Mackey theory); §3.6–3.12,
parameter matrices and Bruhat
  representatives.
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {k G V W ι : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {H K : Subgroup G}
  (r : ι → G) (e : ι ≃ DoubleCoset.Quotient (K : Set G) H)
  (he : ∀ i, DoubleCoset.mk K H (r i) = e i)

/-- Factor an element using the prescribed representative of its double coset. -/
noncomputable def representativeFactorization (g : G) :
    {p : K × H // g = (p.1 : G) * r (e.symm (DoubleCoset.mk K H g)) * p.2} := by
  apply Classical.choice
  have hq := (he (e.symm (DoubleCoset.mk K H g))).trans (e.apply_symm_apply _)
  obtain ⟨a, ha, b, hb, h⟩ := DoubleCoset.eq.mp hq
  exact ⟨⟨(⟨a, ha⟩, ⟨b, hb⟩), h⟩⟩

variable (ρ : Representation k H V) (τ : Representation k K W)

/-- Extend compatible values by covariance from the prescribed representatives. -/
noncomputable def extendRepresentativeFunction (L : ∀ i, MackeyFiber ρ τ (r i))
    (g : G) : V →ₗ[k] W :=
  τ (representativeFactorization r e he g).val.1 ∘ₗ
    (L (e.symm (DoubleCoset.mk K H g))).toLinearMap ∘ₗ
      ρ (representativeFactorization r e he g).val.2

/-- An intertwining kernel is recovered from its double-coset representatives by left and right
covariance. -/
theorem extendRepresentativeFunction_at (L : ∀ i, MackeyFiber ρ τ (r i))
    (i : ι) (a : K) (b : H) :
    extendRepresentativeFunction r e he ρ τ L ((a : G) * r i * b) =
      τ a ∘ₗ (L i).toLinearMap ∘ₗ ρ b := by
  have hq : DoubleCoset.mk K H ((a : G) * r i * b) = e i := by
    simpa using he i
  have hi : e.symm (DoubleCoset.mk K H ((a : G) * r i * b)) = i := by simp [hq]
  have hL := congrArg (fun j => (L j).toLinearMap) hi
  unfold extendRepresentativeFunction
  rw [hL]
  apply fiber_independence
  have hf := (representativeFactorization r e he ((a : G) * r i * b)).property
  simpa only [hi] using hf.symm

/-- Assemble a covariant Mackey kernel from intertwiners at the selected double-coset
representatives. -/
noncomputable def extendRepresentativeKernel (L : ∀ i, MackeyFiber ρ τ (r i)) :
    MackeyKernel ρ τ := by
  refine ⟨extendRepresentativeFunction r e he ρ τ L, ?_⟩
  intro a b g
  let i := e.symm (DoubleCoset.mk K H g)
  obtain ⟨⟨a', b'⟩, hg⟩ := representativeFactorization r e he g
  change g = (a' : G) * r i * b' at hg
  have hab : (a : G) * g * b = ((a * a' : K) : G) * r i * (b' * b : H) := by
    rw [hg]
    simp [mul_assoc]
  rw [hab, extendRepresentativeFunction_at, hg, extendRepresentativeFunction_at]
  ext v
  simp

/-- Kernel decomposition at any complete set of double-coset representatives. -/
noncomputable def kernelDecompositionAt :
    MackeyKernel ρ τ ≃ₗ[k] (∀ i, MackeyFiber ρ τ (r i)) where
  toFun T i :=
    { toLinearMap := T.val (r i)
      isIntertwining' := fun p =>
        (MackeyKernel.stabilizer_relation T p.val.1 p.val.2 (r i) p.property).symm }
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
  invFun := extendRepresentativeKernel r e he ρ τ
  left_inv := by
    intro T
    apply Subtype.ext
    funext g
    change τ (representativeFactorization r e he g).val.1 ∘ₗ
      T.val (r (e.symm (DoubleCoset.mk K H g))) ∘ₗ
      ρ (representativeFactorization r e he g).val.2 = T.val g
    rw [← T.property]
    exact congrArg T.val (representativeFactorization r e he g).property.symm
  right_inv := by
    intro L
    funext i
    apply Representation.IntertwiningMap.ext
    change extendRepresentativeFunction r e he ρ τ L (r i) = (L i).toLinearMap
    have h := extendRepresentativeFunction_at r e he ρ τ L i 1 1
    simpa [Module.End.one_eq_id] using h

/-- Theorem 2.6 with a specified representative for each double coset. -/
noncomputable def mackeyAtRepresentatives [Fintype G] [Fintype H] [CharZero k] :
    (induced H ρ).IntertwiningMap (induced K τ) ≃ₗ[k]
      (∀ i, MackeyFiber ρ τ (r i)) :=
  (mackeyGeometric ρ τ).trans (kernelDecompositionAt r e he ρ τ)

end FiniteGeneralLinear
